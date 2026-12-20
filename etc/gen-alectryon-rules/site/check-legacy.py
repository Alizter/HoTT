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
    publish(old, site)
    assert f'"{page.name}" + location.search + location.hash' in alias.read_text()
    restored = page.read_bytes()
    for i in range(80, 84):
        restored = restored.replace(f'<span id="lab{i}"></span>'.encode(), b'')
    assert restored == original
    doc = BeautifulSoup(page.read_text(), 'html.parser')
    assert doc.select_one('.hott-verbatim') and len(doc.select('[role=heading]')) == 4
    assert doc.select_one('#lab80 + #doc-heading-1')
    assert doc.select_one('#lab83 + [role=heading]').get_text().strip() == 'Connectivity of wedge inclusion'
