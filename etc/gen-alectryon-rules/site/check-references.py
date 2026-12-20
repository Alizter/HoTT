"""Compare the reverse index with the DOM, independently of the tag scanner."""

import json
from pathlib import Path
import sys

from bs4 import BeautifulSoup

page, source, local, imported = map(Path, sys.argv[1:])
html = BeautifulSoup(page.read_text(encoding='utf-8'), 'html.parser')
text = source.read_bytes()

# Both names occur in goals. A reference to transport in the type of a
# hypothesis, for example, must not imply a source use at that step.
for catalog, anchor in [(local, 'abel_in_comm'), (imported, 'transport')]:
    module = catalog.name.removesuffix('.references.json')
    selector = f'a[href="{module}.html#{anchor}"]'
    assert html.select_one('.alectryon-output ' + selector)
    expected = []
    for step in html.select('.alectryon-input [data-range]'):
        if step.select_one(selector):
            offset = int(step['id'].removeprefix('step-'))
            expected.append([offset, 1 + text.count(b'\n', 0, offset)])
    if catalog == local:
        assert expected
    assert json.loads(catalog.read_bytes())[anchor].get(page.stem, []) == expected
