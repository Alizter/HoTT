"""Smoke-test extraction and linking using documents already built by @alectryon."""

from hashlib import sha256
import json
import sys
from pathlib import Path

from bs4 import BeautifulSoup

(source, hartogs, deps, yoneda, overture, hartogs_html, abel, terms,
 integers, group, equiv, pos, modes, syllepsis, category) = map(Path, sys.argv[1:])
fragments, = json.loads(hartogs.read_bytes())

# Initialization feedback must not duplicate the first command.
assert ''.join(f['contents'] for f in fragments).encode() == source.read_bytes()

sentences = [f for f in fragments if f['_type'] == 'sentence']
# A non-BMP character must not shift the sentence boundary.
commands = [s['contents'] for s in sentences if '𝒫' in s['contents']]
assert commands and all(s.endswith('.') for s in commands), 'Bad sentence boundary after 𝒫'

# Test source events and the final kernel environment independently. In
# particular, a proof dependency must survive opacity and not leak into the type.
graph = json.loads(deps.read_bytes())
assert graph['module'] == 'HoTT.Sets.Hartogs'
power = graph['nodes']['HoTT.Sets.Hartogs.power_inj']
start, stop = power['source']
assert source.read_bytes()[start:stop] == b'power_inj'
assert [start, stop, 'def', None, '<>', 'power_inj'] in graph['occurrences']
assert 'PropResizing' in power['signature'] and power['doc'].strip()
assert power['variants']['Universes'] != power['signature']
lemma = graph['nodes']['HoTT.Sets.Hartogs.injective_power_inj']
assert lemma['kind'] == 'opaque' and 'HoTT.Sets.Hartogs.power_inj' in lemma['type']
assert 'HoTT.Basics.Overture.path_forall' in lemma['body']
assert 'HoTT.Basics.Overture.path_forall' not in lemma['type']
# Axioms behind an opaque proof, not just its immediate dependencies.
assert 'HoTT.Basics.Overture.isequiv_apD10' in lemma['assumptions']
assert 'HoTT.Basics.Overture.path_forall' not in lemma['assumptions']

# No proof state survives a direct definition. Check an argument of a
# constructor and the complete body of a named instance.
for path, prefix, solution in [(equiv, 'Definition equiv_idmap ', 'isequiv_idmap'),
                               (pos, 'Instance ishset_pos ', 'hset_pathcoll')]:
    command = next(f for f in json.loads(path.read_bytes())[0] if f['contents'].startswith(prefix))
    (_, _, _, item), = command['hott_inferred']
    assert item['expected'] and item['class'] and solution in item['term'][0]

# Printing some coyoneda terms requires the raw printer fallback.
for path in (hartogs, yoneda):
    data = path.read_bytes()
    assert any(f.get('goals') for f in json.loads(data)[0]), f'No goals in {path}'
    assert b'printer failed!' not in data, f'Failed to print a goal in {path}'


version = next(e[4] for e in graph['occurrences'] if e[2] == 'primitive')
manual = f'https://rocq-prover.org/doc/V{version}.0/refman/' if version in ('9.2', '9.3') else None


def read_page(path):
    page = BeautifulSoup(path.read_text(encoding='utf-8'), 'html.parser')
    ids = [tag['id'] for tag in page.find_all(id=True)]
    assert len(set(ids)) == len(ids), f'Duplicate IDs in {path}'
    for link in page.select('a[href*="#rocq:cmd."]'):
        assert manual and link['href'].startswith(manual)
        assert link.find_parent(class_='alectryon-input') and not link.find_parent('a')
        assert link.get_text() in link['href'].split('#rocq:cmd.')[1].split('-')
        assert link['title'] == 'Rocq reference manual'
    return page


def read_terms(path):
    data = json.loads(path.read_bytes())
    for parts in data['values']:
        for i, key in enumerate(parts):
            if isinstance(key, int):
                assert 0 <= key < len(data['refs'])
                parts[i] = data['refs'][key]
    return data


# Preserve sentence boundaries, even when highlighting and linking Unicode.
page = read_page(hartogs_html)
# A module should not wait on external stylesheets. With scripting disabled,
# its goals must still be available under the original sentence toggles.
assert not page.select('link[rel=stylesheet][href*="//"]')
assert page.select_one('script[defer][src="alectryon.js"]')
goals = page.select('.alectryon-goals')
assert goals and goals == page.select('.alectryon-output noscript .alectryon-goals')
assert [tag.get_text() for tag in page.select('.alectryon-input')] == [s['contents'] for s in sentences]
# Alternate goal and hypothesis printouts have their own reference identities.
forms = read_terms(modes)
labels = set()
for selector in ('.goal-hyps', '.goal-conclusion'):
    fields = page.select(selector + ' [data-goal-modes]')
    assert fields
    for field in fields:
        for label, index in forms['variants'][int(field['data-goal-modes'])].items():
            parts = forms['values'][index]
            assert ''.join(p if isinstance(p, str) else p[0] for p in parts) != field.get_text()
            labels.add(label)
assert labels == {'Universes', 'Implicit arguments', 'Without notation'}
assert any(isinstance(p, list) and p[1] for parts in forms['values'] for p in parts)
assert any(isinstance(p, list) and p[1] is None for parts in forms['values'] for p in parts)

# The timing overlay is keyed by the source digest and exact byte ranges.
raw = source.read_bytes()
assert page.find('meta', attrs={'name': 'hott-source'})['content'] == sha256(raw).hexdigest()
ranges = page.select('.alectryon-input [data-range]')
assert len(ranges) == len(sentences)
assert any(int(span['data-allocated']) > 0 for span in ranges if 'data-allocated' in span.attrs)
# No open proof and an open proof with no focused goals are different states.
assert {s['hott_snapshot'] for s in sentences if not s['goals']} == {False, True}
for span, sentence in zip(ranges, sentences, strict=True):
    assert span.has_attr('data-snapshot') == sentence['hott_snapshot']
    start, stop = map(int, span['data-range'].split(':'))
    assert raw[start:stop] == span.get_text().encode()
    assert int(span['data-line']) == 1 + raw[:start].count(b'\n')
visible = page.select('.alectryon-input, .alectryon-txt, .alectryon-wsp')
assert ''.join(tag.get_text() for tag in visible).encode() == source.read_bytes()
# Only the keyword bytes are links, not the sentence's whitespace, dot or
# arguments. Both keywords in [From HoTT Require Import ...] share a target.
commands = [(raw[start:stop].decode(), name) for start, stop, kind, _, _, name in graph['occurrences']
            if kind == 'vernac']
assert commands[:2] == [('Require', 'Require Import'), ('Import', 'Require Import')]
assert all((word, word) in commands for word in ('Definition', 'Lemma', 'Section', 'Proof', 'Defined', 'Qed'))
if manual:
    links = page.select('a[href*="#rocq:cmd."]')
    assert [(a.get_text(), a['href'].split('#rocq:cmd.')[1].replace('-', ' ')) for a in links] == commands
    assert page.select_one(f'a[href="{manual}proofs/writing-proofs/proof-mode.html#rocq:cmd.Proof"]')
    assert page.select_one(f'a[href="{manual}proof-engine/vernacular-commands.html#rocq:cmd.Require-Import"]')

# An anonymous instance binder and its class reference share a byte offset.
for target, name in [(hartogs_html, 'power_inj'), (overture, 'PropResizing')]:
    href = f'{target.name}#{name}'
    links = page.select(f'.alectryon-input a[href="{href}"]')
    assert any(a.get_text() == name for a in links), f'Missing link to {href}'
    assert (page if target == hartogs_html else read_page(target)).find(id=name), href

# The production itself must be hoverable, not only its opening quote.
page = read_page(overture)
assert any(tag.get_text() == '"A -> B"' for tag in page.select('[data-decl]'))
if manual:
    for keyword in ('Class', 'Inductive', 'Notation'):
        assert page.select_one(f'a[href$="#rocq:cmd.{keyword}"]')
    # A keyword inside an option name isn't a declaration.
    option = next(c for c in page.select('.alectryon-input') if 'Set Polymorphic Inductive Cumulativity' in c.get_text())
    assert not option.select_one('a[href$="#rocq:cmd.Inductive"]')

# The open section Abel is not a module prefix in proof-state links.
page = read_page(abel)
# A local reference belongs to a checked dependency of this field, and
# that dependency must already be in scope. Not all dependencies are visible.
for cls in ('hyp-body', 'goal-conclusion'):
    assert page.select_one(f'.{cls} [data-uses*=":"]')
for goal in page.select('.alectryon-goal'):
    scope = set()
    for row in goal.select('.goal-hyps > span, .goal-conclusion'):
        for field in row.select('[data-uses]'):
            text = field.get_text().encode('utf-16-le')
            for dep in field['data-uses'].split():
                name, *positions = dep.split(':')
                assert name in scope
                for pos in positions:
                    assert text.startswith(name.encode('utf-16-le'), 2 * int(pos))
        if names := row.find('var'):
            scope.update(names.get_text().split(', '))
assert page.select_one('.hott-doc [role="heading"][aria-level="1"]').get_text().strip() == 'Abelianization'
assert page.select_one('.hott-doc [aria-level="2"]').get_text().strip() == 'Definition of abelianization.'
# Resolve prose in the preceding state. A mention before a local declaration
# must not resolve to the declaration that is only introduced later.
assert page.select_one(f'.hott-doc code a[href="{abel.name}#Abel_ind"]')
intro = next(tag for tag in page.select('.hott-doc') if 'We also derive [abel_in]' in tag.get_text())
assert not intro.find('a', href=f'{abel.name}#abel_in')
sentence = page.find(id='Abel_ind').find_parent(class_='alectryon-sentence')
for cls, name in [('hyp-type', 'abel_in_comm'), ('goal-conclusion', 'Abel')]:
    href = f'{abel.name}#{name}'
    assert page.find(id=name) and sentence.select_one(f'.{cls} a[href="{href}"]'), href
assert page.find(id='Abel').find_parent(class_='alectryon-input').get_text().startswith('Definition Abel')

# Skip a known attribute, but never link it as part of the command.
# HoTT's own tactic notations keep their project destinations.
if manual:
    command = page.find(id='sgop_abel').find_parent(class_='alectryon-input')
    assert command.get_text().startswith('#[export] Instance ')
    assert command.select_one(f'a[href="{manual}addendum/type-classes.html#rocq:cmd.Instance"]')
    assert page.select_one(f'a[href="{manual}proof-engine/tactics.html#rocq:tacn.apply"]')
    assert not page.select_one('a[href$="#rocq:tacn.reflexivity"]')

# A local Ltac, imported Tactic Notation and two kinds of scope use.
ltac = page.find(id='ltac:Abel_ind_hprop')
assert ltac.has_attr('data-decl') and 'Local Ltac' in ltac.find_parent(class_='alectryon-input').get_text()
assert 'Definition' in page.find(id='Abel_ind_hprop').find_parent(class_='alectryon-input').get_text()
for token, target in [('Abel_ind_hprop', abel.name + '#ltac:Abel_ind_hprop'),
                      ('snapply', 'HoTT.Basics.Tactics.html#'),
                      ('mc_mult_scope', 'HoTT.Classes.interfaces.canonical_names.html#mc_mult_scope')]:
    assert any(link.get_text() == token for link in page.select(f'a[href^="{target}"]')), token
assert not any(a.get_text() == 'exact' for a in page.select('.alectryon-input a'))

# Inference belongs to this occurrence, not the final global declaration.
inference = read_terms(terms)
assert {t['data-inferred'] for t in page.select('[data-inferred]')} == inference['entries'].keys()


def inferred(tag):
    return inference['entries'][tag['data-inferred']]


def printed(index):
    return ''.join(p if isinstance(p, str) else p[0] for p in inference['values'][index])


command = page.find(id='istrunc_abel').find_parent(class_='alectryon-input')
hole = command.select_one('[data-inferred]')
assert hole.get_text() == '_' and hole['tabindex'] == '0'
instance, = inferred(hole)
assert instance['class'] and instance['expected'] and 'Abel' in printed(instance['type'])
term = inference['values'][instance['term']]
assert term[0] == ['istrunc_truncation', 'HoTT.Truncations.Core.html#Trunc.istrunc_truncation']
assert 'G' in printed(instance['term'])

# A tactic can leave some explicit holes open and solve others immediately.
command = next(c for c in page.select('.alectryon-input')
               if c.get_text().startswith('nrefine (transport_compose '))
holes = [inferred(t)[0] for t in command.select('[data-inferred]') if t.get_text() == '_']
assert len(holes) == 5 and printed(holes[0]['term']) == 'P'
assert holes[-1]['term'] is None and 'transport' in printed(holes[-1]['type'])
args = inferred(page.select_one('a[data-inferred][href$="#surjinj_inv"]'))
assert any(a['name'] == 'A' and not a['class'] for a in args)
assert any(a['class'] and printed(a['term']).startswith('issurjinj_isabel') for a in args)

# Rocqdoc emitted the same ID twice. Keep its first destination without
# making the ambiguous section a reference target or a preview.
page = read_page(group)
sections = [c for c in page.select('.alectryon-input') if c.get_text() == 'Section GroupMovement.']
assert len(sections) == 2 and sections[0].find(id='GroupMovement')
assert not page.find(id='GroupMovement').has_attr('data-decl')
assert not page.select('a[href$="#GroupMovement"]')

# A hint command and the [eauto] argument inside a tactic notation.
assert page.find(id='group_db').has_attr('data-decl')
uses = [a.find_parent(class_='alectryon-input').get_text()
        for a in page.select(f'a[href="{group.name}#group_db"]')]
assert any('Hint Immediate' in s for s in uses)
assert any('eauto with group_db' in s for s in uses)

# Ordinary and rewrite hint databases can have exactly the same names.
page = read_page(category)
for name in ('category', 'morphism'):
    for kind, keyword in [('hintdb', 'Hint Resolve'), ('rewritedb', 'Hint Rewrite')]:
        ident = f'{kind}:{name}'
        assert page.find(id=ident).has_attr('data-decl'), ident
        use = page.select_one(f'a[href="{category.name}#{ident}"]')
        assert keyword in use.find_parent(class_='alectryon-input').get_text(), ident

# Ltac2 recursion, calls under binders, and a quotation in a same-named Ltac.
page = read_page(syllepsis)
if manual:
    assert page.select_one(f'a[href="{manual}language/core/definitions.html#rocq:cmd.Theorem"]')
for ident in ('replace_under_prod', 'make_P', 'count_prod', 'apply_P_on', 'apply_P', 'ltac2:make_P_and_evars'):
    assert page.find(id=ident).has_attr('data-decl'), ident
    assert page.select_one(f'.alectryon-input a[href="{syllepsis.name}#{ident}"]'), ident
command = page.find(id='count_prod').find_parent(class_='alectryon-input')
assert command.select_one(f'a[href="{syllepsis.name}#count_prod"]').get_text() == 'count_prod'
command = page.find(id='ltac:make_P_and_evars').find_parent(class_='alectryon-input')
assert command.select_one(f'a[href="{syllepsis.name}#ltac2:make_P_and_evars"]').get_text() == 'make_P_and_evars'
assert not any(a.get_text() == 'ty' for a in command.select('a'))

# Module, section and inductive share a basename. In particular, recursive
# references inside the inductive must not jump to the module or section.
page = read_page(integers)
for ident, keyword in [('Int', 'Module'), ('sec:Int.Int', 'Section'), ('Int.Int', 'Inductive')]:
    command = page.find(id=ident).find_parent(class_='alectryon-input')
    assert keyword in command.get_text(), ident
assert command.select_one(f'a[href="{integers.name}#Int.Int"]')
assert not command.select_one(f'a[href="{integers.name}#Int"]')
assert page.select_one(f'a[href="{integers.name}#sec:Int.Int"]')
assert page.find(id='Int.int_pred_succ')
assert page.select_one(f'a[href="{integers.name}#int_scope"]').get_text() == 'int_scope'
assert page.select_one(f'a[href="{overture.name}#nat_scope"]').get_text() == 'nat'
