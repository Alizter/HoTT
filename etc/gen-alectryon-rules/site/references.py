"""Invert source links, not goal links or declaration dependency edges."""

from collections import defaultdict
from hashlib import sha256
from html import unescape
import json
from pathlib import Path
import re


# The renderer wraps precisely the source of each command in a step span.
# Track nested syntax spans up to its closing tag, skipping even the goals
# attached to that very command. Only these tags can affect the index.
STEP = re.compile(r'<span\b[^>]* id="step-(\d+)"[^>]*>')
TOKEN = re.compile(r'<span\b|</span>|<a\b[^>]* href="([^"]+)"[^>]*>')


def source_links(html):
    for step in STEP.finditer(html):
        depth = 1
        targets = set()
        for tag in TOKEN.finditer(html, step.end()):
            if tag[1] is not None:
                targets.add(unescape(tag[1]))
            elif tag[0] == '<span':
                depth += 1
            else:
                depth -= 1
                if not depth:
                    break
        if depth:
            raise ValueError(f'Unclosed source step {step[1]}')
        # Pygments can split a single occurrence across several links. There
        # is only one destination per command, even for repeated occurrences.
        yield int(step[1]), targets


def write_references(modules, entries):
    # Shard by target so even a common symbol needs only one module's data.
    digests = {}
    references = {module: {} for module in modules}
    by_url = {}
    for url, _ in entries:
        module, _, anchor = url.partition('.html#')
        by_url[url] = references[module][anchor] = defaultdict(list)
    for module in modules:
        path = module.replace('HoTT.Contrib.', 'contrib/').replace('HoTT.', 'theories/')
        source = Path('..', path.replace('.', '/') + '.v').read_bytes()
        digests[module] = sha256(source).hexdigest()
        previous, line = 0, 1
        for offset, targets in source_links(Path(module + '.html').read_text(encoding='utf-8')):
            line += source.count(b'\n', previous, offset)
            previous = offset
            for url in targets:
                if url in by_url:
                    by_url[url][module].append((offset, line))
    for module, refs in references.items():
        Path(module + '.references.json').write_text(json.dumps(refs, separators=(',', ':')))
    return digests
