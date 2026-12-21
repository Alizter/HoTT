"""Build navigation from the actual pages, without running Rocqdoc."""

from collections import defaultdict
from html import escape
import json
from pathlib import Path
import sys

from declarations import write_graph
from references import write_references


def module_tree(modules):
    # A module can also be a directory: e.g. Basics and Basics.Overture.
    root = {}
    for name in modules:
        node = root
        for part in name.split('.')[1:]:
            node = node.setdefault(part, {})

    def render(node, prefix):
        yield '<ul>'
        for label, children in sorted(node.items()):
            name = prefix + '.' + label
            yield '<li>'
            if children:
                yield f'<details><summary>{escape(label)}</summary>'
            if name in modules:
                text = 'Open ' + label if children else label
                yield f'<a href="{escape(name)}.html">{escape(text)}</a>'
            if children:
                yield from render(children, name)
                yield '</details>'
            yield '</li>'
        yield '</ul>'

    return ''.join(render(root, 'HoTT'))


def symbols(modules):
    for module in modules:
        catalog = json.loads(Path(module + '.previews.json').read_bytes())
        for anchor, entry in catalog.items():
            yield module + '.html#' + anchor, entry['name']


def search_index(entries):
    # Most anchors are the declaration name. Keep explicit anchors for
    # notations, tactics, etc., and send each module prefix only once.
    groups = defaultdict(list)
    for href, label in entries:
        module, _, anchor = href.partition('.html#')
        groups[module].append(label if anchor == label else [anchor, label])
    return json.dumps(groups, separators=(',', ':'))


def symbol_index(entries):
    groups = defaultdict(list)
    for href, label in sorted(entries, key=lambda entry: entry[1].casefold()):
        initial = label[0].upper()
        group = initial if initial in 'ABCDEFGHIJKLMNOPQRSTUVWXYZ' else '*'
        module = href.partition('.html#')[0]
        groups[group].append(f'<li><a href="{escape(href)}">{escape(label)}</a> · {escape(module)}</li>')
    yield '<!doctype html><html lang="en"><meta charset="utf-8"><title>HoTT declarations</title>'
    yield '<meta name="viewport" content="width=device-width, initial-scale=1">'
    yield '<link rel="stylesheet" href="library.css"><link rel="stylesheet" href="preferences.css">'
    yield '<script defer src="preferences.js"></script><main><a href="index.html">HoTT library</a>'
    yield '<h1>Declarations</h1><nav>'
    for key in sorted(groups):
        yield f'<a href="#global_{key}">{key}</a>'
    yield '</nav>'
    for key, rows in sorted(groups.items()):
        yield f'<h2 id="global_{key}">{key}</h2><ul>'
        yield from rows
        yield '</ul>'
    yield '</main></html>'


def main(repository='HoTT/Coq-HoTT', revision='master'):
    imports = {}
    for line in Path('imports.txt').read_text(encoding='utf-8').splitlines():
        name, *deps = line.split()
        imports[name] = sorted(set(deps))
    entries = list(symbols(imports))
    write_graph(imports)
    digests = write_references(imports, entries)
    template = Path(__file__).with_name('index.html').read_text(encoding='utf-8')
    tree = module_tree(imports)
    page = template.replace('<!--modules-->', tree)
    source = f'https://github.com/{repository}/blob/{revision}/'
    Path('browser.js').write_text(f'loadBrowser({json.dumps(tree)}, {json.dumps(source)});')
    Path('index.html').write_text(page, encoding='utf-8')
    Path('toc.html').write_text(page, encoding='utf-8')
    Path('symbols.html').write_text('\n'.join(symbol_index(entries)), encoding='utf-8')
    Path('symbols.js').write_text('loadSymbolGroups(' + search_index(entries) + ');')
    Path('modules.js').write_text('const imports = ' + json.dumps(imports) + ';\n'
                                  'const digests = ' + json.dumps(digests) + ';')


if __name__ == '__main__':
    main(*sys.argv[1:])
