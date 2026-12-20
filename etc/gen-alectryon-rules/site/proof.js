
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
    const walker = document.createTreeWalker(sourceBlock, NodeFilter.SHOW_TEXT);
    const lines = [];
    let atStart = true;
    while (walker.nextNode()) {
        const node = walker.currentNode;
        if (node.parentElement.closest('.alectryon-output')) continue;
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
        const walker = document.createTreeWalker(conclusion, NodeFilter.SHOW_TEXT);
        const ranges = [];
        let offset = 0;
        while (offset < end && walker.nextNode()) {
            const node = walker.currentNode;
            if (offset + node.length > start) {
                const range = new Range();
                range.setStart(node, Math.max(0, start - offset));
                range.setEnd(node, Math.min(node.length, end - offset));
                ranges.push(range);
            }
            offset += node.length;
        }
        for (const range of ranges) range.surroundContents(document.createElement('mark'));
    }

    // fcc records focused goals, not persistent goal identities. Compare
    // adjacent first goals only; never reach across a gap with no goals.
    function compare(previous, sentence) {
        const old = previous.querySelectorAll('.alectryon-goal');
        const goals = sentence.querySelectorAll('.alectryon-goal');
        if (!old.length || !goals.length) return;
        const was = context(old[0]), now = context(goals[0]);
        const changes = [], before = [];
        if (old.length !== goals.length) changes.push(`Goals: ${old.length} → ${goals.length}`);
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
        const prior = old[0].querySelector('.goal-conclusion').textContent;
        const conclusion = goals[0].querySelector('.goal-conclusion');
        if (compact(prior) !== compact(conclusion.textContent)) {
            changes.push('Conclusion changed');
            before.push('⊢ ' + prior);
            conclusion.classList.add('proof-changed');
            highlight(prior, conclusion);
        }
        if (!changes.length) return;
        const diff = document.createElement(before.length ? 'details' : 'div');
        diff.className = 'proof-diff';
        if (before.length) {
            const summary = document.createElement('summary');
            summary.textContent = changes.join(' · ');
            diff.append(summary, 'Previously:\n' + before.join('\n'));
        } else diff.textContent = changes.join(' · ');
        goals[0].before(diff);
    }

    // Keep the original nodes (including Alectryon's handlers and indexes).
    // Nested folds retain their own state when an enclosing section reopens.
    const folds = new Map();
    function fold(opener, last, label) {
        const body = document.createElement('span');
        body.id = `proof-fold-${folds.size}`;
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
    // Render each diff once, on hover, inline expansion or slideshow selection.
    const pending = new Set(), inspected = new Set();
    function inspect(sentence) {
        if (!pending.delete(sentence)) return;
        inspected.add(sentence);
        compare(sentences[sentence.alectryon_index - 1], sentence);
    }

    // Alternate printouts are separate from the initial page. Keep the
    // default syntax-highlighted nodes so switching back is lossless.
    const settings = document.querySelector('.reading-settings');
    if (settings && root.querySelector('[data-goal-modes]')) {
        const label = document.createElement('label');
        const select = document.createElement('select');
        select.name = 'goals';
        for (const name of ['Default', 'Implicit arguments', 'Universes', 'Without notation'])
            select.add(new Option(name));
        label.append('Proof states ', select);
        settings.append(label);
        const originals = new Map();
        let forms;
        select.onchange = async () => {
            if (!forms) {
                select.disabled = true;
                try {
                    const response = await fetch(location.pathname.replace(/\.html$/, '.goals.json'));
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
            for (const diff of root.querySelectorAll('.proof-diff')) diff.remove();
            for (const mark of root.querySelectorAll('.goal-conclusion mark')) mark.replaceWith(...mark.childNodes);
            for (const row of root.querySelectorAll('.proof-changed, .proof-new'))
                row.classList.remove('proof-changed', 'proof-new');
            for (const node of root.querySelectorAll('[data-goal-modes]')) {
                const id = forms.variants[node.dataset.goalModes][select.value];
                if (id !== undefined) {
                    if (!originals.has(node)) originals.set(node, [...node.childNodes]);
                    node.replaceChildren();
                    appendTerm(node, forms.values[id]);
                } else if (originals.has(node)) {
                    node.replaceChildren(...originals.get(node));
                    originals.delete(node);
                }
            }
            for (const sentence of inspected) compare(sentences[sentence.alectryon_index - 1], sentence);
        };
    }
    // Share Alectryon's selection with keyboard navigation and proof links.
    const controls = document.createElement('div');
    controls.className = 'proof-controls';
    controls.hidden = true;
    controls.innerHTML = `<button title="Previous statement" aria-label="Previous statement">▲</button>
        <button title="Next statement" aria-label="Next statement">▼</button>
        <a title="Link to pinned statement"></a><button title="Unpin statement" aria-label="Unpin statement">×</button>`;
    root.append(controls);
    const [previous, next, unpin] = controls.querySelectorAll('button');
    previous.onclick = slideshow.previous;
    next.onclick = slideshow.next;
    unpin.onclick = slideshow.end;
    const observer = new MutationObserver(() => {
        const current = sentences[slideshow.pos];
        controls.hidden = !current;
        if (!current) return;
        unfold(current);
        inspect(current);
        previous.disabled = slideshow.pos === 0;
        next.disabled = slideshow.pos === sentences.length - 1;
        const link = controls.querySelector('a');
        link.href = '#' + step(current).id;
        link.textContent = compact(step(current).textContent);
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
        sentence.prepend(cursor);
        observer.observe(sentence, {attributeFilter: ['class']});
        const section = command.match(/^Section (\S+)\.$/);
        if (section) sections.push({name: section[1], sentence});
        if (sections.length && command === `End ${sections.at(-1).name}.`) {
            const start = sections.pop();
            fold(start.sentence, sentence, 'section ' + start.name);
        }
        if (/^Proof(?:\s|\.)/.test(command)) proof = sentence;
        const goals = sentence.querySelector('.alectryon-goals');
        if (proof && sentence !== proof && goals) {
            pending.add(sentence);
            sentence.addEventListener('mouseenter', () => inspect(sentence), {once: true});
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
        anchor = visible(target) ? target : commands.find(visible);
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
    const pinned = () => sentences[slideshow.pos]?.querySelector('.alectryon-output');
    const checked = () => root.querySelectorAll('.alectryon-sentence input:checked');
    const source = document.querySelector('meta[name="hott-source"]')?.content;
    let timer;
    function save() {
        clearTimeout(timer);
        rememberAnchor();
        const proof = {
            source, pos: slideshow.pos, y: scrollY, output: pinned()?.scrollTop,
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
        window.scrollTo(scrollX, state.y);
        if (pinned()) pinned().scrollTop = state.output || 0;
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
    document.addEventListener('scroll', () => {
        clearTimeout(timer);
        timer = setTimeout(save, 200);
    }, true);
    window.addEventListener('pagehide', save);
    window.addEventListener('pageshow', restore);
    window.addEventListener('popstate', restore);
});
