"""Smoke-test extraction and linking using documents already built by @alectryon."""

import json
import sys
from pathlib import Path

source, hartogs, deps, yoneda, overture, paths, hartogs_html = map(Path, sys.argv[1:])
fragments, = json.loads(hartogs.read_bytes())

# Initialization feedback must not duplicate the first command.
assert ''.join(f['contents'] for f in fragments).encode() == source.read_bytes()

sentences = [f for f in fragments if f['_type'] == 'sentence']
# A non-BMP character must not shift the sentence boundary.
assert any('𝒫' in s['contents'] and s['contents'].endswith(': Hartogs.')
           for s in sentences)

# Check the state after the declaration, not just the presence of some goals.
power_inj = next(s for s in sentences if s['contents'].startswith('Definition power_inj '))
goal, = power_inj['goals']
assert goal['conclusion'] == 'C -> HProp'
assert any(h['names'] == ['p'] and h['type'] == 'C -> HProp'
           for h in goal['hypotheses'])

# Test source events and the final kernel environment independently. In
# particular, a proof dependency must survive opacity and not leak into the type.
graph = json.loads(deps.read_bytes())
assert graph['module'] == 'HoTT.Sets.Hartogs'
power = graph['nodes']['HoTT.Sets.Hartogs.power_inj']
start, stop = power['source']
assert source.read_bytes()[start:stop] == b'power_inj'
assert [start, stop, 'def', None, '<>', 'power_inj'] in graph['occurrences']
assert 'PropResizing' in power['signature'] and 'C -> HProp' in power['signature']
assert power['doc'].startswith('We begin with some results')
lemma = graph['nodes']['HoTT.Sets.Hartogs.injective_power_inj']
assert lemma['kind'] == 'opaque' and 'HoTT.Sets.Hartogs.power_inj' in lemma['type']
assert 'HoTT.Basics.Overture.path_forall' in lemma['body']
assert 'HoTT.Basics.Overture.path_forall' not in lemma['type']

# Printing some coyoneda terms requires the raw printer fallback.
assert b'printer failed!' not in yoneda.read_bytes()

# Rocqdoc's index uses these same anchors. Check both local and imported names.
assert 'id="concat">concat</span>' in overture.read_text(encoding='utf-8')
page = paths.read_text(encoding='utf-8')
assert 'href="HoTT.Basics.Overture.html#concat">concat</a>' in page
assert 'href="HoTT.Basics.PathGroupoids.html#concat_l">concat_l</a>' in page
assert 'id="concat_l">concat_l</span>' in page

# An anonymous instance binder and its class reference share a byte offset.
assert 'href="HoTT.Basics.Overture.html#PropResizing">PropResizing</a>' in hartogs_html.read_text(encoding='utf-8')
