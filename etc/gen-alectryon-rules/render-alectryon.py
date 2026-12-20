"""Render fcc source occurrences and tagged proof terms with Alectryon."""

from bisect import bisect_right
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from functools import cache
from hashlib import md5, sha256
from html import escape, unescape
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).parent.parent / 'alectryon'))
from alectryon import cli, core, html, literate, pygments, transforms
from dominate import tags, util
from docutils.utils.math import MathError
from docutils.utils.math.latex2mathml import tex2mathml


# Preserve existing Rocqdoc-compatible declaration URLs.
@cache
def anchor(name):
    if re.fullmatch(r'''[a-zA-Z0-9._:<>&'"-]+''', name):
        return name
    return md5(name.encode(), usedforsecurity=False).hexdigest()


def qualified(path, name):
    return '.'.join(part for part in (path, name) if part != '<>')


def page_name(module):
    return module.replace('HoTT_Contrib.', 'HoTT.Contrib.')


UNQUALIFIED = {'scope', 'hintdb', 'rewritedb'}
SYNTAX = UNQUALIFIED | {'ltac', 'ltac2', 'tacnot', 'not', 'abbrev'}


def namespace(kind):
    # Rocq reports e.g. 'prf' for a lemma definition and 'thm' for its uses.
    if kind in ('sec', 'mod') or kind in SYNTAX:
        return kind
    if kind in ('binder', 'var'):
        return 'var'
    return 'global'


class Targets:
    """Map Rocq names to unique HTML IDs, keeping sections out of kernel names."""

    def __init__(self, graph):
        definitions = defaultdict(set)
        for start, stop, kind, module, path, name in graph['occurrences']:
            if module is None:
                definitions[namespace(kind), qualified(path, name)].add((start, stop))

        # In particular, a global axiom in an open section has a 'var' event
        # with the section path, but is referenced by its kernel name.
        prefix = graph['module'] + '.'
        for full_name, node in graph['nodes'].items():
            span = node.get('source')
            if not span and 'parent' in node:
                span = graph['nodes'][node['parent']].get('source')
            if span:
                definitions['global', full_name.removeprefix(prefix)].add(tuple(span))

        self.unqualified = {key for key in definitions if key[0] in UNQUALIFIED}
        namespaces = Counter(name for _, name in definitions)
        self.ids = {}
        self.spans = {}
        for key, spans in definitions.items():
            if len(spans) != 1:
                continue  # Indistinguishable redefinitions: don't guess.
            space, name = key
            # Reserve the unadorned ID for a declaration, even if a section
            # with that name precedes it. Keep unambiguous Rocqdoc IDs intact.
            if space != 'global' and namespaces[name] > 1:
                name = f'{space}:{name}'
            ident = anchor(name)
            if ident in self.spans:
                raise ValueError(f'Duplicate anchor in {graph["module"]}: {ident}')
            self.ids[key] = ident
            self.spans[ident], = spans


@cache
def targets(module):
    path = Path('alectryon-html') / (page_name(module) + '.deps.json')
    return Targets(json.loads(path.read_bytes()))


# Sphinx targets shared by the V9.2.0 and V9.3.0 refman/objects.inv files.
# Keep this offline; neither unsupported commands nor other releases get links.
MANUAL = {
    'primitive': ('tacn', {
        'proof-engine/tactics': ('apply', 'eapply', 'assert', 'eassert', 'intros', 'eintros'),
        'proofs/writing-proofs/reasoning-inductives': ('destruct', 'edestruct', 'induction', 'einduction'),
        'proofs/writing-proofs/equality': ('rewrite', 'erewrite'),
    }),
    'vernac': ('cmd', {
        'proofs/writing-proofs/proof-mode': ('Proof', 'Proof using', 'Defined', 'Qed', 'Goal', 'Abort'),
        'proofs/automatic-tactics/auto': ('Proof with',),
        'language/core/definitions': ('Definition', 'Example', 'Theorem', 'Lemma', 'Fact', 'Remark',
                                      'Property', 'Proposition', 'Corollary'),
        'language/core/inductive': ('Inductive', 'Fixpoint'),
        'language/core/coinductive': ('CoInductive', 'CoFixpoint'),
        'language/core/variants': ('Variant',),
        'language/core/records': ('Record', 'Structure'),
        'language/core/assumptions': ('Variable', 'Variables', 'Hypothesis', 'Hypotheses',
                                      'Parameter', 'Parameters', 'Axiom', 'Axioms'),
        'language/core/sections': ('Section', 'Context', 'Let'),
        'language/core/modules': ('Module', 'Module Type', 'Import', 'Export'),
        'language/extensions/arguments-command': ('Arguments',),
        'addendum/type-classes': ('Class', 'Instance', 'Existing Instance', 'Existing Class'),
        'user-extensions/syntax-extensions': ('Notation', 'Infix', 'Reserved Notation', 'Reserved Infix',
                                              'Abbreviation', 'Declare Scope', 'Open Scope', 'Close Scope'),
        'proof-engine/vernacular-commands': ('Require', 'Require Import', 'Require Export'),
    }),
}


@cache
def manual(version, kind, name):
    if version not in ('9.2', '9.3'):
        return None
    role, pages = MANUAL[kind]
    for page, entries in pages.items():
        if name in entries:
            target = name.replace(' ', '-')
            return f'https://rocq-prover.org/doc/V{version}.0/refman/{page}.html#rocq:{role}.{target}'
    return None


def href(module, space, name):
    if not module.startswith(('HoTT.', 'HoTT_Contrib.')):
        return None
    page = page_name(module) + '.html'
    if not name:
        return page
    ident = targets(module).ids.get((space, name))
    return page + '#' + ident if ident else None


@dataclass
class Mark:
    stop: int
    ids: list[tuple[str, bool]] = field(default_factory=list)
    href: str = ''
    inferred: int | None = None

    def wrap(self, text, first):
        attr = '' if self.inferred is None else f' data-inferred="{self.inferred}"'
        if self.href:
            if self.href.startswith('https://rocq-prover.org/'):
                attr += ' title="Rocq reference manual"'
            text = f'<a href="{escape(self.href)}"{attr}>{text}</a>'
        elif attr:
            text = f'<span tabindex="0"{attr}>{text}</span>'
        if first:
            for name, preview in self.ids:
                attr = ' data-decl tabindex="0"' if preview else ''
                text = f'<span id="{escape(name)}"{attr}>{text}</span>'
        return text


def notation_literal(source, start):
    # Rocq locates the opening quote. Include doubled quotes in the literal.
    return re.compile(rb'"(?:[^"]|"")*"').match(source, start)


def source_marks(graph, source, commands):
    current = graph['module']
    result = {}
    local = targets(current)
    for (space, name), ident in local.ids.items():
        start, stop = local.spans[ident]
        if space == 'not' and source[start:stop] == b'"':
            literal = notation_literal(source, start)
            if literal:
                stop = literal.end()
        preview = space in SYNTAX or (space == 'global' and current + '.' + name in graph['nodes'])
        result.setdefault(start, Mark(stop)).ids.append((ident, preview))

    # Rocqdoc repeats IDs for e.g. a reopened section. Browsers navigate
    # to the first occurrence. Preserve that incoming fragment, but don't
    # put ambiguous names in Targets.ids (outgoing links and previews).
    reserved = set(local.spans)
    definitions = ((start, stop, anchor(qualified(path, name)))
                   for start, stop, _, module, path, name in graph['occurrences']
                   if module is None)
    for start, stop, ident in sorted(definitions):
        if ident not in reserved:
            result.setdefault(start, Mark(stop)).ids.append((ident, False))
            reserved.add(ident)

    # Inside a recursive declaration Rocq emits e.g. Int:1 with no module
    # path. Match only a declaration of that kind in the very same command,
    # not a module (or another global) with the same basename.
    def command(offset):
        return bisect_right(commands, offset) - 1

    recursive = defaultdict(set)
    for start, _, kind, module, path, name in graph['occurrences']:
        if module is None and kind in ('ind', 'def', 'proj'):
            recursive[command(start), kind, name].add(qualified(path, name))

    # Scopes, hint databases and rewrite databases each have their own
    # unqualified names. Never choose between multiple declarations.
    @cache
    def owner(kind, name):
        candidates = {m for m in [current, *graph['libraries']]
                      if m.startswith(('HoTT.', 'HoTT_Contrib.')) and (kind, name) in targets(m).unqualified}
        return candidates.pop() if len(candidates) == 1 else None

    links = defaultdict(set)
    for start, stop, kind, module, path, name in graph['occurrences']:
        if kind in UNQUALIFIED and module == '':
            module = owner(kind, name)
        if not module:
            continue
        # Notation ranges may include whitespace, delimiters or even other
        # expressions. Link only an actual token of the notation.
        token = source[start:stop].strip()
        if not token or re.search(rb'\s', token):
            continue
        if kind == 'not' and f"'{token.decode()}'" not in name:
            continue
        key = qualified(path, name)
        if module == current and kind in ('ind', 'def', 'meth') and ':' in name:
            base, _, serial = name.rpartition(':')
            decl = 'proj' if kind == 'meth' else kind
            candidates = recursive[command(start), decl, base]
            if not serial.isdecimal() or len(candidates) != 1:
                continue
            key, = candidates
        url = manual(path, kind, name) if kind in MANUAL else href(module, namespace(kind), key)
        if url:
            start = source.index(token, start, stop)
            links[start].add((start + len(token), url))
    for start, candidates in links.items():
        if len(candidates) == 1:
            # A class name can simultaneously introduce an anonymous binder.
            (stop, url), = candidates
            mark = result.setdefault(start, Mark(stop))
            mark.stop, mark.href = stop, url
    return result


class Terms:
    """Intern repeated printed terms together with their resolved links."""

    def __init__(self):
        self.fields = {}
        self.values = []
        self.refs = {}

    def export(self):
        # Text stays literal. An integer indexes the exact label and resolved
        # destination, shared across fields in this module's sidecar.
        return {'values': self.values, 'refs': list(self.refs)}

    def field(self, data):
        if data is None:
            return None
        text, spans = data
        key = text, tuple(map(tuple, spans))
        if key not in self.fields:
            raw = text.encode()
            parts = []
            pos = 0
            for start, stop, module, name in spans:
                url = href(module, 'global', name) if module is not None else None
                if (module is not None and not url) or not pos <= start < stop <= len(raw):
                    continue
                if pos < start:
                    parts.append(raw[pos:start].decode())
                label = raw[start:stop].decode()
                ref = (label, url) if url else (label, None, name)
                parts.append(self.refs.setdefault(ref, len(self.refs)))
                pos = stop
            if pos < len(raw):
                parts.append(raw[pos:].decode())
            self.fields[key] = len(self.values)
            self.values.append(parts)
        return self.fields[key]


def inference_data(events, marks, source):
    terms = Terms()
    grouped = defaultdict(list)
    for start, stop, arg, data in events:
        grouped[start, stop, tuple(arg or ())].append(data)
    entries = defaultdict(list)
    for (start, stop, arg), candidates in grouped.items():
        if len(candidates) != 1:
            continue  # The same tactic may run in different local contexts.
        mark = marks.get(start)
        if arg:
            module, name, _, binder = arg
            # Only attach to the resolved source reference, never a notation
            # or a merely similar name at an approximate location.
            if not mark or mark.stop != stop or not mark.href or mark.href != href(module, 'global', name):
                continue
        elif not mark and source[start:stop] == b'_':
            binder = None
            mark = marks.setdefault(start, Mark(stop))
        else:
            continue
        mark.inferred = start
        data, = candidates
        entries[start].append(dict(data, name=binder, type=terms.field(data['type']), term=terms.field(data['term'])))
    return {'entries': entries, **terms.export()}


class Links:
    def __init__(self, links):
        self.links = links
        self.starts = sorted(links)

    def link_text(self, data, base):
        offset, end = base, base + len(data)
        while offset < end:
            idx = bisect_right(self.starts, offset)
            stop = min(end, self.starts[idx]) if idx < len(self.starts) else end
            start = self.starts[idx - 1] if idx else None
            mark = self.links.get(start)
            active = mark and offset < mark.stop
            if active:
                stop = min(stop, mark.stop)
            text = escape(data[offset - base:stop - base].decode())
            yield mark.wrap(text, offset == start) if active else text
            offset = stop


class LinkedHtml(html.HtmlGenerator):
    def __init__(self, module, links):
        super().__init__(pygments.make_highlighter('html', 'coq'), module)
        self.links = links
        self.heading = 0
        self.offset = 0

    def gen_goals(self, goals):
        # With scripting enabled the browser keeps this as a single raw text
        # node until the reader inspects the sentence. Without it Alectryon's
        # ordinary checkbox controls still have the fully rendered goals.
        with tags.noscript():
            super().gen_goals(goals)

    def gen_fragment(self, fr):
        if isinstance(fr, core.RichSentence):
            # Alectryon attaches whitespace on either side of a command.
            self.offset = fr.input.props['source_offset'] + len(fr.input.contents.encode())
            self.offset += sum(len(s.encode()) for s in fr.suffixes)
            return super().gen_fragment(fr)
        offset = self.offset
        self.offset += len(fr.contents.encode())
        # Partition only gaps between fcc sentences. In particular, (** ... *)
        # in a string, command, or nested comment isn't a new documentation block.
        if '(**' not in fr.contents:
            return super().gen_fragment(fr)
        for part in literate.partition_literate(literate.COQ, fr.contents, transforms.COQDOC_OPEN):
            text = str(part.v)
            if isinstance(part, literate.Comment) and not transforms.CoqdocFragment(text).special:
                self.documentation(text, offset)
            elif text:
                super().gen_fragment(core.Text(text))
            offset += len(text.encode())

    def prose(self, text, offset):
        # Dollar signs are common in HoTT notation. Only explicit TeX
        # delimiters request MathML. Unsupported expressions stay verbatim.
        data = text.encode()
        pos = 0
        inline = rb'\[(?:[^\[\]\n]|\[[^\[\]\n]*\])+\]'
        for match in re.finditer(rb'\\\((.+?)\\\)|\\\[(.+?)\\\]|' + inline, data, re.S):
            util.raw(''.join(self.links.link_text(data[pos:match.start()], offset + pos)))
            if match[0].startswith(b'['):
                with tags.code():
                    util.raw(''.join(self.links.link_text(match[0], offset + match.start())))
            else:
                try:
                    math = tex2mathml((match[1] or match[2]).decode(), as_block=bool(match[2]))
                except (MathError, ValueError):
                    util.text(match[0].decode())
                else:
                    with tags.span(title=match[0].decode()):
                        util.raw(math)
            pos = match.end()
        util.raw(''.join(self.links.link_text(data[pos:], offset + pos)))

    def documentation(self, text, offset):
        # A single comment can contain several headings (e.g. Yoneda).
        body = text[3:-2]
        offset += 3
        with tags.span(cls='alectryon-txt hott-doc'):
            tags.span('(**', cls='hott-marker')
            pos = 0
            # Starred lines inside a Rocqdoc verbatim diagram are not headings.
            blocks = r'^[ \t]*<<[ \t]*\r?\n.*?^[ \t]*>>|^[ \t]*(\*{1,4})[ \t]+([^\n]+)'
            for heading in re.finditer(blocks, body, re.M | re.S):
                before = body[pos:heading.start()]
                self.prose(before, offset)
                if not heading[1]:
                    tags.code(heading[0], cls='hott-verbatim')
                    offset += len((before + heading[0]).encode())
                    pos = heading.end()
                    continue
                marker = body[heading.start():heading.start(2)]
                tags.span(marker, cls='hott-marker')
                self.heading += 1
                offset += len((before + marker).encode())
                with tags.span(role='heading', aria_level=len(heading[1]),
                               id=f'doc-heading-{self.heading}'):
                    self.prose(heading[2], offset)
                offset += len(heading[2].encode())
                pos = heading.end()
            self.prose(body[pos:], offset)
            tags.span('*)', cls='hott-marker')

    def highlight_enriched(self, code):
        highlighted = super().highlight_enriched(code)
        if 'source_offset' in code.props or 'links' in code.props:
            self.link_highlighted(code, highlighted)
        if 'uses' in code.props:
            modes = f' data-goal-modes="{code.props["modes"]}"' if 'modes' in code.props else ''
            uses = escape(code.props['uses'])
            highlighted.text = f'<span data-uses="{uses}"{modes}>{highlighted.text}</span>'
        return highlighted

    def link_highlighted(self, code, highlighted):
        links = code.props.get('links', self.links)
        offset = code.props.get('source_offset', 0)
        # Split only text nodes so a link can never cross a syntax tag. If
        # Pygments normalized text (e.g. CRLF), use the original, unstyled
        # bytes rather than applying offsets to different text.
        chunks = re.split(r'(<[^>]+>)', highlighted.text)
        chunks[::2] = map(unescape, chunks[::2])
        if ''.join(chunks[::2]) != code.contents:
            chunks = [code.contents]
        for i in range(0, len(chunks), 2):
            data = chunks[i].encode()
            chunks[i] = ''.join(links.link_text(data, offset))
            offset += len(data)
        highlighted.text = ''.join(chunks)
        if 'source_offset' in code.props:
            start = code.props['source_offset']
            memory = f' data-allocated="{code.props["allocated"]}"' if 'allocated' in code.props else ''
            snapshot = ' data-snapshot' if code.props['snapshot'] else ''
            highlighted.text = (f'<span id="step-{start}" data-range="{start}:{offset}" data-line="{code.props["line"]}"{memory}{snapshot}>'
                                f'{highlighted.text}</span>')


def attach(code, spans, uses):
    # Local highlights are only interactive in the pinned goal. Keep checked
    # positions in the dependency list (e.g. 'x:4:12 y' for two occurrences
    # of x and an implicit use of y), not a DOM element per occurrence.
    positions = {name: [name] for name in uses}
    raw = code.contents.encode()
    links = {}
    pos = offset = 0
    for start, stop, module, name in spans:
        if module is None:
            if name not in positions or raw[start:stop] != name.encode():
                continue
            # Rocq offsets count UTF-8 bytes, DOM text offsets UTF-16 units.
            offset += len(raw[pos:start].decode().encode('utf-16-le')) // 2
            pos = start
            positions[name].append(str(offset))
        elif url := href(module, 'global', name):
            links[start] = Mark(stop, href=url)
    code.props['uses'] = ' '.join(':'.join(p) for p in positions.values())
    if spans:
        code.props['links'] = Links(links)


def catalog(graph, commands, sentences):
    module = graph['module']
    entries = {}
    for (space, name), ident in targets(module).ids.items():
        if space in ('var', 'sec'):
            continue
        entry = {'name': name}
        if space in SYNTAX:
            start, stop = targets(module).spans[ident]
            i = bisect_right(commands, start) - 1
            if i >= 0 and start < stop <= commands[i] + len(sentences[i].encode()):
                entry['syntax'] = sentences[i]
                if space == 'not':
                    literal = notation_literal(sentences[i].encode(), start - commands[i])
                    if literal:
                        entry['name'] = literal[0].decode()
        elif space == 'global':
            node = graph['nodes'].get(module + '.' + name)
            if node:
                entry['signature'] = node['signature']
                for field in ('doc', 'assumptions', 'variants'):
                    if field in node:
                        entry[field] = node[field]
        entries[ident] = entry
    return entries


def render(deps, document, output):
    graph = json.loads(deps.read_bytes())
    data = json.loads(document.read_bytes())
    metadata = [(g.pop('hott_links'), g.pop('hott_modes'), g.pop('hott_uses'))
                for f in data[0] for g in f.get('goals', [])]
    snapshots = [f.pop('hott_snapshot', False) for f in data[0]]
    inferred = [event for f in data[0] for event in f.pop('hott_inferred', [])]
    allocations = [f.pop('hott_allocated', None) for f in data[0]]
    fragments, = cli.decode_json(data)
    source = bytearray()
    commands = []
    enriched = list(transforms.enrich_sentences(fragments))
    line = 1
    for raw, fr, allocated, snapshot in zip(fragments, enriched, allocations, snapshots, strict=True):
        if isinstance(fr, core.RichSentence):
            commands.append(len(source))
            fr.input.props['source_offset'] = len(source)
            fr.input.props['line'] = line
            fr.input.props['snapshot'] = snapshot
            if allocated is not None:
                fr.input.props['allocated'] = allocated
        line += raw.contents.count('\n')
        source.extend(raw.contents.encode())
    terms = Terms()
    variants = {}

    def goal_field(code, spans, modes, uses):
        if code is None:
            return
        attach(code, spans, uses)
        if modes:
            key = tuple((label, terms.field(data)) for label, data in modes.items())
            code.props['modes'] = variants.setdefault(key, len(variants))

    goals = (goal for fr in enriched for goal in transforms.fragment_goals(fr))
    for goal, (spans, modes, uses) in zip(goals, metadata, strict=True):
        goal_field(goal.conclusion, spans[0], modes[0], uses[0])
        for hyp, links, forms, deps in zip(goal.hypotheses, spans[1:], modes[1:], uses[1:], strict=True):
            goal_field(hyp.body, links[0], forms[0], deps[0])
            goal_field(hyp.type, links[1], forms[1], deps[1])
    displays = {'variants': list(map(dict, variants)), **terms.export()}
    output.with_suffix('.goals.json').write_bytes(json.dumps(displays, ensure_ascii=False, separators=(',', ':')).encode())

    marks = source_marks(graph, source, commands)
    info = inference_data(inferred, marks, source)
    # Inferred terms can outweigh all the visible text on a large page.
    output.with_suffix('.inferred.json').write_bytes(json.dumps(info, ensure_ascii=False, separators=(',', ':')).encode())
    renderer = LinkedHtml(output.stem, Links(marks))
    # Do not run literate transforms that strip Fail, interpret comments as
    # directives or move comments into inputs. Keep fcc's sentence boundaries.
    snippets = renderer.gen([transforms.group_hypotheses(enriched)])
    # Prefer installed fonts and Alectryon's system fallbacks. Fetching two
    # third-party stylesheets blocks both first paint and the reader script.
    html.ASSETS.IBM_PLEX_CDN = html.ASSETS.FIRA_CODE_CDN = ''
    html.ADDITIONAL_HEADS.append(f'<meta name="hott-source" content="{sha256(source).hexdigest()}">')
    page = cli.dump_html_standalone(
        snippets, document.name, 'centered', html_minification=False,
        include_banner=True, assets=[], html_classes=[], body_only=False,
        ctx=dict(fpath=str(document), driver_configs={}, include_vernums=False))
    # All reader setup runs on DOMContentLoaded; parse the source in parallel
    # with downloading the script rather than blocking the parser in <head>.
    page = page.replace('<script src="alectryon.js"', '<script defer src="alectryon.js"', 1)
    output.write_text(page, encoding='utf-8')
    sentences = [fr.input.contents for fr in enriched if isinstance(fr, core.RichSentence)]
    output.with_suffix('.previews.json').write_text(json.dumps(catalog(graph, commands, sentences)))


if __name__ == '__main__':
    render(*map(Path, sys.argv[1:]))
