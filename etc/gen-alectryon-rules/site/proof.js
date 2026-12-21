
window.addEventListener('DOMContentLoaded', () => {
    const root = document.querySelector('.alectryon-root');
    const {slideshow} = Alectryon;
    const {sentences} = slideshow;
    const wide = matchMedia('screen and (min-width: 60rem)');
    const adapt = () => Alectryon.styles.setStyle(wide.matches ? 'windowed' : 'centered');
    adapt();
    const step = sentence => sentence.querySelector('.alectryon-input [data-range]');
    const compact = text => text.replace(/\s+/g, ' ').trim();

    // Number physical source lines, not wrapped rows or generated proof text.
    // Insert empty markers before folding so hidden lines keep their numbers.
    const sourceBlock = root.querySelector('.alectryon-io');
    // Skip entire proof states instead of visiting every hidden term token.
    const walker = document.createTreeWalker(sourceBlock, NodeFilter.SHOW_ELEMENT | NodeFilter.SHOW_TEXT, node => {
        if (node.nodeType === Node.TEXT_NODE) return NodeFilter.FILTER_ACCEPT;
        return node.classList.contains('alectryon-output') ? NodeFilter.FILTER_REJECT : NodeFilter.FILTER_SKIP;
    });
    const lines = [];
    let atStart = true;
    while (walker.nextNode()) {
        const node = walker.currentNode;
        if (atStart) lines.push([node, 0]);
        for (const match of node.data.matchAll(/\n(?!$)/g)) lines.push([node, match.index + 1]);
        atStart = node.data.endsWith('\n');
    }
    // A line links to its first command. The pinned selection below also
    // exposes an exact permalink for later commands on the same line.
    const first = new Map();
    for (const input of sourceBlock.querySelectorAll('[data-range]')) {
        const line = Number(input.dataset.line);
        if (!first.has(line)) first.set(line, input.id);
    }
    sourceBlock.style.setProperty('--line-width', `${String(lines.length).length}ch`);
    for (let i = lines.length - 1; i >= 0; i--) {
        const [node, offset] = lines[i];
        const id = first.get(i + 1);
        const marker = document.createElement(id ? 'a' : 'span');
        marker.className = 'source-line';
        marker.dataset.number = i + 1;
        if (id) {
            marker.href = '#' + id;
            marker.title = `Link to line ${i + 1}`;
            marker.setAttribute('aria-label', marker.title);
        } else marker.setAttribute('aria-hidden', 'true');
        // Keep the permalink outside the command's label and identifier links.
        const sentence = id && node.parentElement.closest('.alectryon-sentence');
        if (sentence && !offset) sentence.prepend(marker);
        else (offset ? node.splitText(offset) : node).before(marker);
    }

    // Alectryon groups consecutive names of the same type. Compare each
    // independently, so that introducing y alongside x doesn't change x.
    function context(goal) {
        const result = new Map();
        for (const row of goal.querySelectorAll('.goal-hyps > span')) {
            const names = row.querySelector('var').textContent;
            const type = compact(row.textContent.slice(names.length)); // includes local definitions
            for (const name of names.split(', ')) result.set(name, {row, type});
        }
        return result;
    }

    // Mark the changed span between common token prefixes and suffixes.
    // Wrap text nodes individually to preserve syntax colouring and links.
    function highlight(before, conclusion) {
        const tokens = text => Array.from(text.matchAll(/[\p{L}\p{N}_']+|\S/gu));
        const a = tokens(before), b = tokens(conclusion.textContent);
        let i = 0, j = b.length, k = a.length;
        while (i < j && i < k && a[i][0] === b[i][0]) i++;
        while (j > i && k > i && a[k - 1][0] === b[j - 1][0]) { j--; k--; }
        if (i === j) return; // pure deletion: visible in the previous conclusion
        const start = b[i].index, end = b[j - 1].index + b[j - 1][0].length;
        wrapRanges(conclusion, [{start, end}], () => document.createElement('mark'));
    }

    // Work backwards within each text node: splitting it can't invalidate
    // any earlier offset. A reference may cross syntax-highlighting tags.
    function wrapRanges(field, ranges, makeTag) {
        const walker = document.createTreeWalker(field, NodeFilter.SHOW_TEXT);
        const nodes = [];
        let offset = 0;
        while (walker.nextNode()) {
            nodes.push({node: walker.currentNode, offset});
            offset += walker.currentNode.length;
        }
        let i = nodes.length - 1;
        for (const ref of ranges.sort((a, b) => b.start - a.start)) {
            while (i >= 0 && nodes[i].offset >= ref.end) i--;
            for (let j = i; j >= 0; j--) {
                const {node, offset} = nodes[j];
                if (offset + node.length <= ref.start) break;
                const range = new Range();
                range.setStart(node, Math.max(0, ref.start - offset));
                range.setEnd(node, Math.min(node.length, ref.end - offset));
                range.surroundContents(makeTag(ref));
            }
        }
    }

    // fcc records focused goals, not persistent goal identities. Compare
    // adjacent first goals only; never reach across a gap with no goals.
    function compare(previous, sentence) {
        const old = previous.querySelectorAll('.alectryon-goal');
        const goals = sentence.querySelectorAll('.alectryon-goal');
        if (!old.length || !goals.length) return;
        const counts = old.length !== goals.length ? `Goals: ${old.length} → ${goals.length}` : '';
        compareFirst(old[0], goals[0], counts);
    }

    function compareFirst(old, goal, counts, expand = false) {
        const was = context(old), now = context(goal);
        const changes = [], before = [];
        for (const [name, {row, type}] of now) {
            if (was.get(name)?.type === type) continue;
            const kind = was.has(name) ? 'Changed' : 'New';
            row.classList.add(kind === 'New' ? 'proof-new' : 'proof-changed');
            changes.push(`${kind}: ${name}`);
        }
        for (const [name, {type}] of was) {
            if (!now.has(name)) changes.push(`Removed: ${name}`);
            if (now.get(name)?.type !== type) before.push(name + ' ' + type);
        }
        const prior = old.querySelector('.goal-conclusion').textContent;
        const conclusion = goal.querySelector('.goal-conclusion');
        if (compact(prior) !== compact(conclusion.textContent)) {
            changes.push('Conclusion changed');
            before.push('⊢ ' + prior);
            conclusion.classList.add('proof-changed');
            highlight(prior, conclusion);
        }
        if (!changes.length && expand) changes.push('No visible change to the first goal');
        if (counts) changes.unshift(counts);
        if (!changes.length) return;
        const diff = document.createElement(before.length ? 'details' : 'div');
        diff.className = 'proof-diff';
        if (before.length) {
            const summary = document.createElement('summary');
            summary.textContent = changes.join(' · ');
            diff.append(summary, 'Previously:\n' + before.join('\n'));
            diff.open = expand;
        } else diff.textContent = changes.join(' · ');
        goal.before(diff);
    }

    // Keep the original nodes (including Alectryon's handlers and indexes).
    // Nested folds retain their own state when an enclosing section reopens.
    const folds = new Map();
    function endsLine(sentence) {
        const tail = sentence.lastElementChild;
        return tail?.classList.contains('alectryon-wsp') && tail.textContent.endsWith('\n');
    }
    function fold(opener, last, label) {
        const body = document.createElement('span');
        body.id = `proof-fold-${folds.size}`;
        // Only split the inline formatting context at actual line boundaries.
        // Proof. and Qed. can share a line with each other or another command.
        if (opener !== last && endsLine(opener) && endsLine(last)) body.className = 'source-chunk';
        const range = new Range();
        if (opener === last) range.setStartBefore(opener);
        else range.setStartAfter(opener);
        range.setEndAfter(last);
        range.surroundContents(body);
        const button = document.createElement('button');
        button.type = 'button';
        button.className = 'proof-fold';
        button.setAttribute('aria-controls', body.id);
        if (opener === last) button.dataset.excerpt = label + '…';
        function set(hidden) {
            body.hidden = hidden;
            button.setAttribute('aria-expanded', String(!hidden));
            button.title = (hidden ? 'Expand ' : 'Collapse ') + label;
            button.setAttribute('aria-label', button.title);
        }
        set(false);
        folds.set(body, set);
        button.onclick = () => { set(!body.hidden); save(); };
        (opener === last ? body : opener).before(button);
    }

    for (const doc of root.querySelectorAll('.hott-doc')) {
        if (doc.textContent.length > 320 || doc.textContent.split('\n').length > 5)
            fold(doc, doc, 'documentation: ' + compact(doc.textContent.replace(/^\(\*+\s*\**/, '')).slice(0, 50));
    }
    // Only parse the two snapshots needed for Before, After and Diff. The
    // noscript text is the renderer's escaped HTML, not Rocq source or JSON.
    let applyPrinting;
    function materialise(sentence) {
        const stored = sentence?.querySelector('.alectryon-output noscript');
        if (!stored) return;
        stored.outerHTML = stored.textContent;
        applyPrinting?.(sentence);
        sentence.dispatchEvent(new Event('goal-ready', {bubbles: true}));
    }
    const pending = new Set(), inspected = new Set();
    function inspect(sentence) {
        const previous = sentences[sentence.alectryon_index - 1];
        materialise(sentence);
        materialise(previous);
        if (!pending.delete(sentence)) return;
        inspected.add(sentence);
        compare(previous, sentence);
    }

    // Alternate printouts are separate from the initial page. Keep the
    // default syntax-highlighted nodes so switching back is lossless.
    const settings = document.querySelector('.reading-settings');
    if (settings && root.querySelector('.alectryon-output noscript, [data-goal-modes]')) {
        const label = document.createElement('label');
        const select = document.createElement('select');
        select.name = 'goals';
        for (const name of ['Default', 'Implicit arguments', 'Universes', 'Without notation'])
            select.add(new Option(name));
        label.append('Proof states ', select);
        settings.append(label);
        const originals = new Map();
        let forms;
        function print(scope) {
            for (const node of scope.querySelectorAll('[data-goal-modes]')) {
                const id = forms.variants[node.dataset.goalModes][select.value];
                if (id !== undefined) {
                    if (!originals.has(node)) originals.set(node, [...node.childNodes]);
                    node.replaceChildren();
                    appendTerm(node, forms, id);
                    node.dataset.alternate = '';
                } else if (originals.has(node)) {
                    node.replaceChildren(...originals.get(node));
                    delete node.dataset.alternate;
                    originals.delete(node);
                }
            }
        }
        select.onchange = async () => {
            if (!forms) {
                select.disabled = true;
                try {
                    const response = await fetch(location.pathname.replace(/\.html$/, '.goals.json') + readerVersion);
                    if (!response.ok) throw new Error();
                    forms = await response.json();
                } catch {
                    select.selectedIndex = 0;
                    label.append(' Alternate displays unavailable');
                    return;
                }
                select.disabled = false;
            }
            document.dispatchEvent(new Event('goal-display'));
            document.dispatchEvent(new Event('goal-printing'));
            clearDiff(sourceBlock);
            applyPrinting = select.selectedIndex ? print : null;
            print(sourceBlock);
            for (const sentence of inspected) compare(sentences[sentence.alectryon_index - 1], sentence);
            preview();
            renderPane();
        };
    }

    function clearDiff(scope) {
        for (const diff of scope.querySelectorAll('.proof-diff')) diff.remove();
        for (const mark of scope.querySelectorAll('.goal-conclusion mark')) mark.replaceWith(...mark.childNodes);
        for (const row of scope.querySelectorAll('.proof-changed, .proof-new'))
            row.classList.remove('proof-changed', 'proof-new');
    }

    // The pane owns just one copy of a focused goal. Never move a sentence's
    // output: it may also be expanded inline, folded or used as the next Before.
    const pane = document.createElement('aside');
    pane.className = 'proof-pane';
    pane.hidden = true;
    pane.setAttribute('aria-label', 'Pinned proof state');
    pane.innerHTML = `<div class="proof-tools">
        <div role="group" aria-label="Statement state">
            <button>Before</button><button>After</button><button>Diff</button>
        </div>
        <select aria-label="Focused goal"></select>
        <label title="Keep transitive dependencies of the conclusion, including implicit arguments"><input type="checkbox"> Relevant only <small></small></label>
        </div>
        <div class="proof-state alectryon-io highlight" tabindex="0" role="region" aria-label="Goal contents"></div>
        <div class="proof-controls">
        <button title="Previous statement" aria-label="Previous statement">▲</button>
        <button title="Next statement" aria-label="Next statement">▼</button>
        <a aria-live="polite"></a><small title="CI real time"></small><button title="Unpin statement" aria-label="Unpin statement">×</button></div>`;
    // Showing an output inside the long source <pre> makes the browser
    // reflow the whole module on every hover and pin. Keep a single inert
    // preview beside it instead. Inline mode still uses the real output.
    const hover = document.createElement('aside');
    hover.className = 'proof-hover alectryon-io highlight';
    hover.inert = true;
    root.append(pane, hover);
    let hovered;
    function preview() {
        hover.replaceChildren();
        if (!hovered || pinned || !root.classList.contains('alectryon-windowed')) return;
        inspect(hovered);
        const copy = hovered.querySelector('.alectryon-output').cloneNode(true);
        for (const node of copy.querySelectorAll('[id]')) node.removeAttribute('id');
        hover.append(copy);
    }
    const contents = pane.querySelector('.proof-state');
    const modes = pane.querySelectorAll('.proof-tools button');
    const picker = pane.querySelector('select');
    const relevant = pane.querySelector('input');
    const [previous, next, unpin] = pane.querySelectorAll('.proof-controls button');
    previous.onclick = slideshow.previous;
    next.onclick = slideshow.next;
    unpin.onclick = slideshow.end;
    let pinned, view = 'After', index = 0;
    for (const button of modes) button.onclick = () => {
        view = button.textContent;
        index = 0;
        renderPane();
        save();
    };
    picker.onchange = () => { index = picker.selectedIndex; renderPane(); };
    relevant.onchange = renderPane;
    pane.addEventListener('change', save);

    // IDs are scoped to this goal. Walk the telescope backwards to include
    // the types and bodies needed by each retained name, without reordering.
    function localContext(goal) {
        // Materialise local tokens only for this goal. Alternate printouts
        // already carry their own local spans, not the default offsets.
        const dependencies = new Map();
        for (const field of goal.querySelectorAll('[data-uses]')) {
            const ids = [], ranges = [];
            for (const entry of field.dataset.uses.split(' ').filter(Boolean)) {
                const [name, ...starts] = entry.split(':');
                ids.push(name);
                for (const pos of starts) ranges.push({name, start: +pos, end: +pos + name.length});
            }
            dependencies.set(field, ids);
            if (ranges.length && !field.hasAttribute('data-alternate')) wrapRanges(field, ranges, ({name}) => {
                const span = document.createElement('span');
                span.dataset.local = name;
                return span;
            });
        }
        const uses = field => dependencies.get(field);
        const conclusion = goal.querySelector('.goal-conclusion [data-uses]');
        if (!conclusion) return; // Older pages have no checked dependency data.
        const needed = new Set(uses(conclusion));
        const rows = [...goal.querySelectorAll('.goal-hyps > span')];
        relevant.parentElement.hidden = !rows.length;
        // A local occurrence selects its binder. Plain text in a shared
        // type selects the whole row, not an arbitrary one of its names.
        let selected = new Set();
        goal.onclick = event => {
            if (event.target.closest('a') || event.ctrlKey || event.metaKey || event.shiftKey ||
                event.altKey || (event.detail && !getSelection().isCollapsed)) return;
            const local = event.target.closest('[data-local]')?.dataset.local;
            const name = local || event.target.closest('var button')?.textContent;
            const row = event.target.closest('.goal-hyps > span');
            if (!name && !row) return;
            const ids = name ? [name] : Array.from(row.querySelectorAll('var button'), b => b.textContent);
            const same = ids.length === selected.size && ids.every(id => selected.has(id));
            selected = new Set(same ? [] : ids);
            for (const button of goal.querySelectorAll('var button'))
                button.setAttribute('aria-pressed', selected.has(button.textContent));
            for (const ref of goal.querySelectorAll('[data-local]'))
                ref.classList.toggle('proof-use', selected.has(ref.dataset.local));
            // Hidden arguments and section dependencies may have no token.
            for (const field of goal.querySelectorAll('[data-uses]'))
                field.classList.toggle('proof-implicit', uses(field).some(id => selected.has(id)) && !field.querySelector('.proof-use'));
        };
        let total = 0, shown = 0;
        for (const row of rows.reverse()) {
            const names = row.querySelector('var');
            // Alectryon joins the declaration IDs from fcc with a literal comma and space.
            const all = names.textContent.split(', ');
            const ids = all.filter(id => !relevant.checked || needed.has(id));
            total += all.length;
            shown += ids.length;
            if (!ids.length) { row.remove(); continue; }
            for (const field of row.querySelectorAll('[data-uses]'))
                for (const id of uses(field)) needed.add(id);
            names.replaceChildren();
            for (const id of ids) {
                const button = document.createElement('button');
                button.textContent = id;
                button.title = `Highlight uses of ${id} (dotted underline for dependencies without a tagged occurrence)`;
                button.setAttribute('aria-pressed', 'false');
                if (names.childNodes.length) names.append(', ');
                names.append(button);
            }
        }
        relevant.parentElement.querySelector('small').textContent = relevant.checked ? `(${shown} of ${total})` : '';
    }

    function snapshot(sentence) {
        if (!sentence) return;
        const goals = sentence.querySelectorAll('.alectryon-goal');
        if (goals.length || step(sentence).hasAttribute('data-snapshot')) return goals;
    }
    function renderPane() {
        if (!pinned) return;
        document.dispatchEvent(new Event('goal-display'));
        contents.replaceChildren();
        contents.scrollTo(0, 0);
        const before = snapshot(sentences[slideshow.pos - 1]), after = snapshot(pinned);
        const goals = view === 'Before' ? before : after;
        for (const button of modes) button.setAttribute('aria-pressed', button.textContent === view);
        picker.hidden = view === 'Diff' || !(goals?.length > 1);
        relevant.parentElement.hidden = true;
        const describe = group => !group ? 'No snapshot recorded' : !group.length ? 'No focused goals' :
            `${group.length} focused goal${group.length === 1 ? '' : 's'}`;
        if (view === 'Diff' && (!before?.length || !after?.length)) {
            contents.textContent = `Before: ${describe(before)}\nAfter: ${describe(after)}`;
            return;
        }
        if (!goals?.length) { contents.textContent = describe(goals); return; }
        if (!goals[index] || view === 'Diff') index = 0;
        if (!picker.hidden) {
            picker.replaceChildren(...Array.from(goals, (_, i) => new Option(`Goal ${i + 1} of ${goals.length}`)));
            picker.selectedIndex = index;
        }
        const goal = goals[index].cloneNode(true);
        // Alectryon's separator for extra goals toggles the original context.
        const toggle = goal.querySelector('label.goal-separator');
        if (toggle) {
            const separator = document.createElement('span');
            separator.className = 'goal-separator';
            separator.append(...toggle.childNodes);
            toggle.replaceWith(separator);
        }
        clearDiff(goal);
        contents.append(goal);
        if (view === 'Diff') {
            const note = `First focused goals · ${before.length} → ${after.length}`;
            compareFirst(before[0], goal, note, true);
        }
        localContext(goal);
    }

    function syncSelection(saved) {
        const current = sentences[slideshow.pos];
        if (current === pinned && !saved) return;
        pinned = current;
        pane.hidden = !current;
        preview();
        if (!current) {
            document.dispatchEvent(new Event('goal-display'));
            contents.replaceChildren();
            view = 'After';
            return;
        }
        unfold(current);
        inspect(current);
        previous.disabled = slideshow.pos === 0;
        next.disabled = slideshow.pos === sentences.length - 1;
        const input = step(current), link = pane.querySelector('.proof-controls a');
        link.href = '#' + input.id;
        link.textContent = compact(input.textContent);
        link.title = 'Link to pinned statement: ' + link.textContent;
        const timing = pane.querySelector('.proof-controls small');
        timing.textContent = '';
        loadTimes().then(times => {
            const sample = times?.[input.dataset.range];
            const time = Array.isArray(sample) ? sample[0] : sample;
            if (current === pinned && Number.isFinite(time)) timing.textContent = elapsed(time);
        });
        index = saved?.index ?? 0;
        if (saved) {
            view = saved.view ?? 'After';
            relevant.checked = !!saved.relevant;
        }
        renderPane();
    }
    // Back/Forward can occur without a scroll or a link click. Record
    // keyboard movement and unpinning as soon as the selection changes.
    const observer = new MutationObserver(() => {
        if (sentences[slideshow.pos] !== pinned) save();
    });
    const sections = [];
    let proof;
    for (const sentence of sentences) {
        const input = step(sentence);
        const command = compact(input.textContent);
        const cursor = document.createElement('button');
        cursor.className = 'proof-cursor';
        cursor.tabIndex = -1; // Ctrl/Cmd + arrows already navigate the statements.
        cursor.title = 'Pin statement: ' + command.slice(0, 80);
        cursor.onclick = event => {
            event.stopPropagation();
            if (slideshow.pos === sentence.alectryon_index) slideshow.end();
            else selectStep(sentence);
            save();
        };
        // Alectryon emits no toggle for a recorded empty focus.
        if (input.hasAttribute('data-snapshot') && !sentence.querySelector('.alectryon-output')) {
            input.onclick = event => {
                if (root.classList.contains('alectryon-windowed') && !event.target.closest('a') &&
                    !event.ctrlKey && !event.metaKey) cursor.click();
            };
        }
        sentence.prepend(cursor);
        observer.observe(sentence, {attributeFilter: ['class']});
        const section = command.match(/^Section (\S+)\.$/);
        if (section) sections.push({name: section[1], sentence});
        if (sections.length && command === `End ${sections.at(-1).name}.`) {
            const start = sections.pop();
            fold(start.sentence, sentence, 'section ' + start.name);
        }
        if (/^Proof(?:\s|\.)/.test(command)) proof = sentence;
        if (sentence.querySelector('.alectryon-output')) {
            if (proof && sentence !== proof && sentence.querySelector('noscript, .alectryon-goals')) pending.add(sentence);
            sentence.addEventListener('pointerenter', event => {
                if (event.pointerType === 'touch') return;
                hovered = sentence;
                preview();
            });
            sentence.addEventListener('pointerleave', () => {
                if (hovered !== sentence) return;
                hovered = null;
                hover.replaceChildren();
            });
            sentence.addEventListener('change', () => inspect(sentence), {once: true});
        }
        if (proof && /^(Qed|Defined|Admitted|Abort|Save)\b/.test(command)) {
            fold(proof, sentence, 'proof');
            proof = null;
        }
    }

    function selectStep(sentence) {
        if (root.classList.contains('alectryon-windowed')) {
            slideshow.navigate(sentence.alectryon_index, true);
        } else {
            // A slideshow target floats over the following source in inline mode.
            slideshow.end();
            const toggle = sentence.querySelector(':scope > .alectryon-toggle');
            if (toggle) toggle.checked = true;
        }
        inspect(sentence);
    }

    // At a breakpoint the browser has already rewrapped the old layout.
    // Remember a visible source anchor while saving the reading position.
    const commands = Array.from(root.querySelectorAll('[data-range]'));
    let anchor, top;
    function rememberAnchor() {
        const visible = node => {
            const rect = node?.getBoundingClientRect();
            return rect && rect.top >= 0 && rect.top < innerHeight && rect.height;
        };
        const target = root.querySelector('.alectryon-input :target');
        // A step often leaves the viewport unchanged. Reuse a visible anchor
        // instead of measuring every preceding command on each selection.
        if (visible(target)) anchor = target;
        else if (!visible(anchor)) anchor = commands.find(visible);
        top = anchor?.getBoundingClientRect().top;
    }
    wide.addEventListener('change', () => {
        const selected = sentences[slideshow.pos];
        adapt();
        if (selected) selectStep(selected);
        if (anchor) window.scrollBy(0, anchor.getBoundingClientRect().top - top);
        save();
    });

    function unfold(target) {
        let hidden = false;
        for (let node = target; node; node = node.parentElement) {
            if (node.hidden && folds.has(node)) {
                folds.get(node)(false);
                hidden = true;
            }
        }
        if (hidden) target.scrollIntoView({block: 'center'});
    }

    function reveal() {
        // popstate can precede the browser's update of :target.
        let target;
        try { target = document.getElementById(decodeURIComponent(location.hash.slice(1))); }
        catch { return; }
        if (!target) return;
        unfold(target);
        if (target.matches('[data-range]')) {
            selectStep(target.closest('.alectryon-sentence'));
        }
    }

    // Keep the page and pinned goal positions in the history entry.
    // This live collection includes extra-goal toggles parsed on demand.
    const toggles = sourceBlock.getElementsByTagName('input');
    const checked = () => Array.from(toggles).filter(input => input.checked && input.closest('.alectryon-sentence'));
    const source = document.querySelector('meta[name="hott-source"]')?.content;
    let timer;
    function save() {
        clearTimeout(timer);
        // A click can save before the selection observer has run.
        syncSelection();
        rememberAnchor();
        const proof = {
            source, pos: slideshow.pos, y: scrollY, view, index, relevant: relevant.checked, output: contents.scrollTop,
            open: Array.from(checked(), input => input.id),
            folded: Array.from(folds.keys()).filter(body => body.hidden).map(body => body.id)
        };
        history.replaceState({...history.state, proof}, '');
    }
    function restore() {
        clearTimeout(timer);
        const state = history.state?.proof;
        if (!state || state.source !== source) { reveal(); save(); return; }
        for (const [body, set] of folds) set(state.folded.includes(body.id));
        for (const input of checked()) input.checked = false;
        for (const id of state.open) {
            const input = document.getElementById(id);
            if (input) {
                input.checked = true;
                inspect(input.closest('.alectryon-sentence'));
            }
        }
        if (state.pos < 0) slideshow.end();
        else selectStep(sentences[state.pos]);
        syncSelection(state);
        window.scrollTo(scrollX, state.y);
        contents.scrollTop = state.output || 0;
        rememberAnchor();
    }
    document.addEventListener('click', event => {
        const link = event.target.closest('a[href]');
        if (!link) return;
        if (link.hash && link.href === location.href) reveal();
        save();
    }, true);
    document.addEventListener('change', event => {
        if (event.target.closest('.alectryon-sentence')) save();
    });
    document.addEventListener('scroll', event => {
        if (event.target !== document && event.target !== contents) return;
        clearTimeout(timer);
        timer = setTimeout(save, 200);
    }, true);
    window.addEventListener('pagehide', save);
    window.addEventListener('pageshow', restore);
    window.addEventListener('popstate', restore);
});
