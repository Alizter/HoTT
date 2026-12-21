"""Small shared reader metadata, independent of the rendered module pages."""

import json
from pathlib import Path
import sys

repository, revision = sys.argv[1:]
source = f'https://github.com/{repository}/blob/{revision}/'
modules = {line.split()[0] for line in Path('imports.txt').read_text(encoding='utf-8').splitlines()}
# Breadcrumbs can link to a directory only if it is also a module.
parents = set()
for module in modules:
    while '.' in module:
        module = module.rpartition('.')[0]
        if module in modules:
            parents.add(module)
print(f'const githubSource = {json.dumps(source)};')
print(f'const parentModules = new Set({json.dumps(sorted(parents))});')
