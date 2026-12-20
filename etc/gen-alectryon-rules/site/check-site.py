"""Check that the static tree, search and graph refer to the rendered site."""

import json
from pathlib import Path
import sys

from bs4 import BeautifulSoup

index, modules, symbols, declarations, module, previews = map(Path, sys.argv[1:])
imports = json.loads(modules.read_text().removeprefix('const imports = ').removesuffix(';'))
entries = json.loads(symbols.read_text().removeprefix('loadSymbols(').removesuffix(');'))
page = BeautifulSoup(index.read_bytes(), 'html.parser', from_encoding='utf-8')
links = page.select('#browse a[href]')
assert {a['href'] for a in links} == {name + '.html' for name in imports}
assert all(dep in imports for deps in imports.values() for dep in deps)
assert 'HoTT.Basics' in imports[module.stem]
assert 'HoTT.Basics.Overture' not in imports[module.stem]  # indirect import
assert [module.name + '#Abel_ind', 'Abel_ind'] in entries
nodes = json.loads(declarations.read_text().removeprefix('loadDeclarations(').removesuffix(');'))
urls = {url for url, _ in entries}
kinds = {url: kind for url, _, kind, _ in nodes}
assert len(kinds) == len(nodes) and kinds.keys() <= urls
# The path picker disambiguates repeated names by qualifying with the module.
assert len({url.partition('.html#')[0] + '.' + name for url, name, _, _ in nodes}) == len(nodes)
assert all(i != j and 0 <= j < len(nodes) for i, (_, _, _, deps) in enumerate(nodes) for j in deps)
assert kinds[module.name + '#Abel_ind'] == 'definition'
assert kinds['HoTT.Basics.Overture.html#paths'] == 'inductive'
edges = next(deps for url, _, _, deps in nodes if url == module.name + '#Abel_ind')
assert module.name + '#abel_in_comm' in {nodes[j][0] for j in edges}
preview = json.loads(previews.read_bytes())['abel_in_comm']
assert preview['doc'] and 'abel_in' in preview['signature']
assert BeautifulSoup(module.read_bytes(), 'html.parser', from_encoding='utf-8').find(id='Abel_ind')
