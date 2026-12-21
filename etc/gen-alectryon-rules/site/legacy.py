"""Prepare the unpacked Alectryon pages and Rocqdoc aliases at deployment."""

from hashlib import sha256
from pathlib import Path
import re
import sys


# Rocqdoc numbers headings across files in invocation order. Read the actual
# labels, not a reconstruction of Make's (or Dune's) input order. Compare
# levels rather than titles: Rocqdoc substitutes e.g. → for -> in notation.
SECTION = re.compile(r'<a id="(lab\d+)"></a><h(\d) class="section">')
HEADING = re.compile(r'<span aria-level="(\d)" id="doc-heading-\d+" role="heading">')


def align(sections, headings):
    rest = iter(headings)
    return {label: next((h for h in rest if h[1] == level), None)
            for label, level in sections}


def add_labels(sections, page, filename):
    # Starred ASCII diagrams can introduce extra Alectryon headings. Only
    # use positions forced by the original order in *both* directions.
    headings = list(HEADING.finditer(page))
    first = align(sections, headings)
    last = align(reversed(sections), reversed(headings))
    aliases = {}
    for label, heading in first.items():
        if heading is None or heading != last[label]:
            print(f'No unique heading for {filename}#{label}', file=sys.stderr)
        elif f' id="{label}"' not in page:
            aliases[heading.start()] = f'<span id="{label}"></span>'
    return HEADING.sub(lambda m: aliases.get(m.start(), '') + m[0], page)


def publish(legacy, site):
    # A cached pre-HoTT Alectryon bundle knows nothing about side panels or
    # previews. Version the URLs here, not in the renderer: CSS and JS edits
    # should not invalidate every module's highlighting and proof states.
    versions = {name: sha256((site / name).read_bytes()).hexdigest()[:16]
                for name in ('alectryon.js', 'alectryon.css', 'pygments.css')}
    # The graph loader and its packed edge format must be updated together.
    explorer = sha256()
    for name in ('search.js', 'symbols.js', 'graph.js', 'graph-layout.js', 'graph.css', 'modules.js', 'declarations.js'):
        explorer.update((site / name).read_bytes())
    for name in ('index.html', 'toc.html'):
        page = site / name
        updated = page.with_suffix('.tmp')
        updated.write_text(page.read_text().replace('"search.js"', f'"search.js?v={explorer.hexdigest()[:16]}"'))
        updated.replace(page)
    for source in legacy.glob('HoTT*.html'):
        if not re.fullmatch(r'HoTT(?:_Contrib)?\.[\w.]+\.html', source.name):
            continue  # Make also documents the test suite.
        target = site / source.name.replace('HoTT_Contrib.', 'HoTT.Contrib.')
        sections = SECTION.findall(source.read_text())
        # Keep source line endings, including CRLF, byte-for-byte.
        head, end, body = target.read_bytes().decode().partition('</head>')
        for name, version in versions.items():
            head = head.replace(f'"{name}"', f'"{name}?v={version}"')
        if sections:
            body = add_labels(sections, body, target.name)
        # The archive preserves Dune's read-only file permissions.
        updated = target.with_suffix('.tmp')
        updated.write_bytes((head + end + body).encode())
        updated.replace(target)
        if source.name != target.name:
            # Keep the canonical pathname for previews and reverse references.
            (site / source.name).write_text(
                f'<!doctype html><title>{target.stem}</title>\n'
                f'<script>location.replace("{target.name}" + location.search + location.hash)</script>\n'
                f'<a href="{target.name}">{target.stem}</a>\n')


if __name__ == '__main__':
    publish(*map(Path, sys.argv[1:]))
