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
groups = json.loads(symbols.read_text().removeprefix('loadSymbolGroups(').removesuffix(');'))
assert groups.keys() <= imports.keys()
entries = []
for name, group in groups.items():
    for item in group:
        anchor, label = (item, item) if isinstance(item, str) else item
        entries.append([name + '.html#' + anchor, label])
page = BeautifulSoup(index.read_bytes(), 'html.parser', from_encoding='utf-8')
# The home page can search its module tree without loading either graph.
scripts = {s['src'] for s in page.select('script[src]')}
assert not {'symbols.js', 'modules.js', 'graph-layout.js', 'graph.js', 'declarations.js'} & scripts
links = page.select('#browse a[href]')
assert {a['href'] for a in links} == {name + '.html' for name in imports}
assert all(dep in imports for deps in imports.values() for dep in deps)
assert 'HoTT.Basics' in imports[module.stem]
assert 'HoTT.Basics.Overture' not in imports[module.stem]  # indirect import
assert [module.name + '#Abel_ind', 'Abel_ind'] in entries
nodes = json.loads(declarations.read_text().removeprefix('loadDeclarationEdges(').removesuffix(');'))
urls = {url for url, _ in entries}
kinds = {url: kind for url, _, kind, _, _ in nodes}
counts = {url: count for url, _, _, count, _ in nodes}
assert counts[module.name + '#Abel_ind'] is None
assert counts['HoTT.Sets.Hartogs.html#injective_power_inj'] > 0
assert len(kinds) == len(nodes) and kinds.keys() <= urls
# The path picker disambiguates repeated names by qualifying with the module.
assert len({url.partition('.html#')[0] + '.' + name for url, name, _, _, _ in nodes}) == len(nodes)
for i, (_, _, _, _, edges) in enumerate(nodes):
    targets = [edge >> 2 for edge in edges]
    assert len(set(targets)) == len(edges) and i not in targets
    assert all(0 <= j < len(nodes) for j in targets)
    assert all(edge & 3 for edge in edges)
assert kinds[module.name + '#Abel_ind'] == 'definition'
assert kinds['HoTT.Basics.Overture.html#paths'] == 'inductive'


def dependencies(source):
    edges = next(deps for url, _, _, _, deps in nodes if url == source)
    return {nodes[edge >> 2][0]: edge & 3 for edge in edges}


assert module.name + '#abel_in_comm' in dependencies(module.name + '#Abel_ind')
over = 'HoTT.Basics.Overture.html#'
paths = 'HoTT.Basics.PathGroupoids.html#'
assert dependencies(paths + 'ap_homotopic') == {
    over + 'inverse': 1, paths + 'moveL_pV': 2, paths + 'concat_Ap': 2,
    over + 'ap': 3, over + 'paths': 3, over + 'concat': 3,
}
catalog = json.loads(previews.read_bytes())
assert [entry for entry in entries if entry[0].startswith(module.name + '#')] == [
    [module.name + '#' + anchor, data['name']] for anchor, data in catalog.items()]
preview = catalog['abel_in_comm']
assert preview['doc'] and 'abel_in' in preview['signature']
assert BeautifulSoup(module.read_bytes(), 'html.parser', from_encoding='utf-8').find(id='Abel_ind')
