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
                # Keep one edge per target, with type and body in the low two bits.
                deps = {dep: 1 for dep in node['type']}
                for dep in node['body'] or []:
                    deps[dep] = deps.get(dep, 0) | 2
                nodes[name] = url, label, node['kind'], count, deps

    # Send each URL only once. Exclude self-references and names without
    # source locations (e.g. generated auxiliary constants and Corelib).
    ids = {name: i for i, name in enumerate(nodes)}
    rows = []
    for name, (url, label, kind, count, deps) in nodes.items():
        edges = sorted(4 * ids[d] + flags for d, flags in deps.items() if d != name and d in ids)
        rows.append((url, label, kind, count, edges))
    Path('declarations.js').write_text('loadDeclarationEdges(' + json.dumps(rows, separators=(',', ':')) + ');')
