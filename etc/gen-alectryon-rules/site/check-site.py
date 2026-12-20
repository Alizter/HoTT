"""Check that the static tree, search and graph refer to the rendered site."""

import json
from pathlib import Path
import sys

from bs4 import BeautifulSoup

index, modules, symbols, declarations, module, previews = map(Path, sys.argv[1:])
imports_line, digests_line = modules.read_text().splitlines()
imports = json.loads(imports_line.removeprefix('const imports = ').removesuffix(';'))
digests = json.loads(digests_line.removeprefix('const digests = ').removesuffix(';'))
assert digests.keys() == imports.keys()
entries = json.loads(symbols.read_text().removeprefix('loadSymbols(').removesuffix(');'))
page = BeautifulSoup(index.read_bytes(), 'html.parser', from_encoding='utf-8')
# The home page can search its module tree without loading either graph.
assert not {'modules.js', 'graph.js', 'declarations.js'} & {s['src'] for s in page.select('script[src]')}
links = page.select('#browse a[href]')
assert {a['href'] for a in links} == {name + '.html' for name in imports}
assert all(dep in imports for deps in imports.values() for dep in deps)
assert 'HoTT.Basics' in imports[module.stem]
assert 'HoTT.Basics.Overture' not in imports[module.stem]  # indirect import
assert [module.name + '#Abel_ind', 'Abel_ind'] in entries
nodes = json.loads(declarations.read_text().removeprefix('loadDeclarations(').removesuffix(');'))
urls = {url for url, _ in entries}
kinds = {url: kind for url, _, kind, _, _ in nodes}
counts = {url: count for url, _, _, count, _ in nodes}
assert counts[module.name + '#Abel_ind'] is None
assert counts['HoTT.Sets.Hartogs.html#injective_power_inj'] > 0
assert len(kinds) == len(nodes) and kinds.keys() <= urls
# The path picker disambiguates repeated names by qualifying with the module.
assert len({url.partition('.html#')[0] + '.' + name for url, name, _, _, _ in nodes}) == len(nodes)
assert all(i != j and 0 <= j < len(nodes) for i, (_, _, _, _, deps) in enumerate(nodes) for j in deps)
assert kinds[module.name + '#Abel_ind'] == 'definition'
assert kinds['HoTT.Basics.Overture.html#paths'] == 'inductive'
edges = next(deps for url, _, _, _, deps in nodes if url == module.name + '#Abel_ind')
assert module.name + '#abel_in_comm' in {nodes[j][0] for j in edges}
preview = json.loads(previews.read_bytes())['abel_in_comm']
assert preview['doc'] and 'abel_in' in preview['signature']
assert BeautifulSoup(module.read_bytes(), 'html.parser', from_encoding='utf-8').find(id='Abel_ind')
