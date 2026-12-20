"""Compact the direct kernel dependencies to a graph of navigable declarations."""

import json
from pathlib import Path


def write_graph(modules):
    nodes = {}
    for module in modules:
        data = json.loads(Path(module + '.deps.json').read_bytes())
        catalog = json.loads(Path(module + '.previews.json').read_bytes())
        targets = {entry['name']: module + '.html#' + anchor
                   for anchor, entry in catalog.items() if 'signature' in entry}
        for name, node in data['nodes'].items():
            label = name.removeprefix(data['module'] + '.')
            url = targets.get(label)
            if url:
                # None means the query was not run; zero means closed.
                count = len(node['assumptions']) if 'assumptions' in node else None
                deps = set(node['type']).union(node['body'] or [])
                nodes[name] = url, label, node['kind'], count, deps

    # Send each URL only once. Exclude self-references and names without
    # source locations (e.g. generated auxiliary constants and Corelib).
    ids = {name: i for i, name in enumerate(nodes)}
    rows = [(url, label, kind, count, sorted(ids[d] for d in deps if d != name and d in ids))
            for name, (url, label, kind, count, deps) in nodes.items()]
    Path('declarations.js').write_text('loadDeclarations(' + json.dumps(rows) + ');')
