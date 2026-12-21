"""Exercise deployment against a small Rocqdoc fixture, not a Rocqdoc build."""

from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from bs4 import BeautifulSoup

from legacy import publish


with TemporaryDirectory() as tmp:
    site = Path(tmp)
    old = site / 'legacy'
    old.mkdir()
    # Wedge has a starred diagram between its last two level-2 headings.
    # Its stars must not introduce spurious sections or shift later labels.
    page = site / 'HoTT.Contrib.Example.html'
    original = Path(sys.argv[1]).read_text().replace('\n', '\r\n').encode()
    page.write_bytes(original)
    page.chmod(0o444)
    alias = site / 'HoTT_Contrib.Example.html'
    (old / alias.name).write_text(''.join(
        f'<a id="lab{i}"></a><h{level} class="section">Title</h{level}>'
        for i, level in enumerate([1, 3, 2, 2], 80)))
    assets = ('alectryon.js', 'alectryon.css', 'pygments.css')
    for name in (*assets, 'search.js', 'symbols.js', 'graph.js', 'graph-layout.js', 'graph.css', 'modules.js', 'declarations.js'):
        (site / name).write_text(name)
    for name in ('index.html', 'toc.html'):
        (site / name).write_text('<script src="search.js"></script>')
    publish(old, site)
    assert 'search.js?v=' in (site / 'index.html').read_text()
    assert (site / 'index.html').read_text() == (site / 'toc.html').read_text()
    assert f'"{page.name}" + location.search + location.hash' in alias.read_text()
    restored = page.read_bytes()
    doc = BeautifulSoup(restored, 'html.parser', from_encoding='utf-8')
    for name in assets:
        attr = 'src' if name.endswith('.js') else 'href'
        url = doc.head.select_one(f'[{attr}^="{name}?v="]')[attr]
        restored = restored.replace(url.encode(), name.encode())
    for i in range(80, 84):
        restored = restored.replace(f'<span id="lab{i}"></span>'.encode(), b'')
    assert restored == original
    assert doc.select_one('.hott-verbatim') and len(doc.select('[role=heading]')) == 4
    assert doc.select_one('#lab80 + #doc-heading-1')
    assert doc.select_one('#lab83 + [role=heading]').get_text().strip() == 'Connectivity of wedge inclusion'
