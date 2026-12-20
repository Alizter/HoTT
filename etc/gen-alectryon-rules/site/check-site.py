"""Check that the static tree, search and graph refer to the rendered site."""

import json
from pathlib import Path
import sys

from bs4 import BeautifulSoup

index, modules, symbols, module = map(Path, sys.argv[1:])
imports = json.loads(modules.read_text().removeprefix('const imports = ').removesuffix(';'))
entries = json.loads(symbols.read_text().removeprefix('loadSymbols(').removesuffix(');'))
page = BeautifulSoup(index.read_bytes(), 'html.parser', from_encoding='utf-8')
links = page.select('#browse a[href]')
assert {a['href'] for a in links} == {name + '.html' for name in imports}
assert all(dep in imports for deps in imports.values() for dep in deps)
assert 'HoTT.Basics' in imports[module.stem]
assert 'HoTT.Basics.Overture' not in imports[module.stem]  # indirect import
assert [module.name + '#Abel_ind', 'Abel_ind'] in entries
assert BeautifulSoup(module.read_bytes(), 'html.parser', from_encoding='utf-8').find(id='Abel_ind')
