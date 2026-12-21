var Alectryon;
(function(Alectryon) {
    (function (slideshow) {
        function anchor(sentence) { return "#" + sentence.id; }

        function current_sentence() { return slideshow.sentences[slideshow.pos]; }

        function unhighlight() {
            var sentence = current_sentence();
            if (sentence) sentence.classList.remove("alectryon-target");
            slideshow.pos = -1;
        }

        function highlight(sentence) {
            sentence.classList.add("alectryon-target");
        }

        function scroll(sentence) {
            // Put the top of the current fragment close to the top of the
            // screen, but scroll it out of view if showing it requires pushing
            // the sentence past half of the screen.  If sentence is already in
            // a reasonable position, don't move.
            var parent = sentence.parentElement;
            /* We want to scroll the whole document, so start at root… */
            while (parent && !parent.classList.contains("alectryon-root"))
                parent = parent.parentElement;
            /* … and work up from there to find a scrollable element.
               parent.scrollHeight can be greater than parent.clientHeight
               without showing scrollbars, so we add a 10px buffer. */
            while (parent && parent.scrollHeight <= parent.clientHeight + 10)
                parent = parent.parentElement;
            /* <body> and <html> elements can have their client rect overflow
             * the window if their height is unset, so scroll the window
             * instead */
            if (parent && (parent.nodeName == "BODY" || parent.nodeName == "HTML"))
                parent = null;

            var rect = function(e) { return e.getBoundingClientRect(); };
            var parent_box = parent ? rect(parent) : { y: 0, height: window.innerHeight },
                sentence_y = rect(sentence).y - parent_box.y,
                fragment_y = rect(sentence.parentElement).y - parent_box.y;

            // The assertion below sometimes fails for the first element in a block.
            // console.assert(sentence_y >= fragment_y);

            if (sentence_y < 0.1 * parent_box.height ||
                sentence_y > 0.7 * parent_box.height) {
                (parent || window).scrollBy(
                    0, Math.max(sentence_y - 0.5 * parent_box.height,
                                fragment_y - 0.1 * parent_box.height));
            }
        }

        function highlighted(pos) {
            return slideshow.pos == pos;
        }

        function navigate(pos, inhibitScroll) {
            unhighlight();
            slideshow.pos = Math.min(Math.max(pos, 0), slideshow.sentences.length - 1);
            var sentence = current_sentence();
            highlight(sentence);
            if (!inhibitScroll)
                scroll(sentence);
        }

        var keys = {
            PAGE_UP: 33,
            PAGE_DOWN: 34,
            ARROW_UP: 38,
            ARROW_DOWN: 40,
            h: 72, l: 76, p: 80, n: 78
        };

        function onkeydown(e) {
            e = e || window.event;
            if (e.ctrlKey || e.metaKey) {
                if (e.keyCode == keys.ARROW_UP)
                    slideshow.previous();
                else if (e.keyCode == keys.ARROW_DOWN)
                    slideshow.next();
                else
                    return;
            } else {
                // if (e.keyCode == keys.PAGE_UP || e.keyCode == keys.p || e.keyCode == keys.h)
                //     slideshow.previous();
                // else if (e.keyCode == keys.PAGE_DOWN || e.keyCode == keys.n || e.keyCode == keys.l)
                //     slideshow.next();
                // else
                return;
            }
            e.preventDefault();
        }

        function start() {
            slideshow.navigate(0);
        }

        function toggleHighlight(idx) {
            if (highlighted(idx))
                unhighlight();
            else
                navigate(idx, true);
        }

        function handleClick(evt) {
            if (evt.ctrlKey || evt.metaKey) {
                var sentence = evt.currentTarget;

                // Ensure that the goal is shown on the side, not inline
                var checkbox = sentence.getElementsByClassName("alectryon-toggle")[0];
                if (checkbox)
                    checkbox.checked = false;

                toggleHighlight(sentence.alectryon_index);
                evt.preventDefault();
            }
        }

        function init() {
            document.onkeydown = onkeydown;
            slideshow.pos = -1;
            slideshow.sentences = Array.from(document.getElementsByClassName("alectryon-sentence"));
            slideshow.sentences.forEach(function (s, idx) {
                s.addEventListener('click', handleClick, false);
                s.alectryon_index = idx;
            });
        }

        slideshow.start = start;
        slideshow.end = unhighlight;
        slideshow.navigate = navigate;
        slideshow.next = function() { navigate(slideshow.pos + 1); };
        slideshow.previous = function() { navigate(slideshow.pos + -1); };
        window.addEventListener('DOMContentLoaded', init);
    })(Alectryon.slideshow || (Alectryon.slideshow = {}));

    (function (styles) {
        var styleNames = ["centered", "floating", "windowed"];

        function className(style) {
            return "alectryon-" + style;
        }

        function setStyle(style) {
            var root = document.getElementsByClassName("alectryon-root")[0];
            styleNames.forEach(function (s) {
                root.classList.remove(className(s)); });
            root.classList.add(className(style));
        }

        function init() {
            var banner = document.getElementsByClassName("alectryon-banner")[0];
            if (banner) {
                banner.append(" Style: ");
                styleNames.forEach(function (styleName, idx) {
                    var s = styleName;
                    var a = document.createElement("a");
                    a.onclick = function() { setStyle(s); };
                    a.append(styleName);
                    if (idx > 0) banner.append("; ");
                    banner.appendChild(a);
                });
                banner.append(".");
            }
        }

        window.addEventListener('DOMContentLoaded', init);

        styles.setStyle = setStyle;
    })(Alectryon.styles || (Alectryon.styles = {}));
})(Alectryon || (Alectryon = {}));

window.addEventListener('DOMContentLoaded', () => {
    const banner = document.querySelector('.alectryon-banner');
    if (banner) {
        const home = document.createElement('a');
        home.href = 'index.html';
        home.textContent = 'HoTT library';
        const graph = document.createElement('a');
        const page = decodeURIComponent(location.pathname.split('/').pop());
        graph.href = 'index.html#graph=' + encodeURIComponent(page);
        graph.textContent = 'Dependencies';
        banner.prepend(home, ' · ', graph, ' — ');
        // Replace Alectryon's bubble legend, retaining attribution and controls.
        const bubble = banner.querySelector('.alectryon-bubble');
        if (bubble) {
            bubble.previousSibling.textContent = '. ';
            bubble.nextSibling.textContent = ' Line numbers link to commands. Use ';
            const hint = document.createElement('span');
            hint.className = 'goal-hint';
            hint.textContent = 'Click a proof command to show or hide its goals.';
            const side = document.createElement('span');
            side.className = 'windowed-hint';
            side.textContent = 'Hover to preview goals. Click to pin; click again or use × to unpin.';
            bubble.replaceWith(hint, side);
        }
    }
    // Preserve normal Ctrl/Cmd-click on links inside clickable sentences.
    document.querySelector('.alectryon-io').addEventListener('click', event => {
        if ((event.ctrlKey || event.metaKey) && event.target.closest('a[href]'))
            event.stopPropagation();
    }, true);

    // Pin a single goal in the side panel without moving the source.
    document.addEventListener('change', event => {
        const toggle = event.target;
        if (!toggle.matches('.alectryon-windowed .alectryon-sentence > .alectryon-toggle')) return;
        const sentence = toggle.parentElement;
        toggle.checked = false;
        if (sentence.classList.contains('alectryon-target')) Alectryon.slideshow.end();
        else Alectryon.slideshow.navigate(sentence.alectryon_index, true);
    });
});
const githubSource = "https://github.com/Alizter/HoTT/blob/2840d07174a67a5e64820e147298b20af1668f10/";
const parentModules = new Set(["HoTT.Algebra.AbGroups", "HoTT.Algebra.AbSES", "HoTT.Algebra.Groups", "HoTT.Algebra.Rings", "HoTT.Basics", "HoTT.Categories", "HoTT.Categories.Additive", "HoTT.Categories.Adjoint", "HoTT.Categories.Adjoint.Composition", "HoTT.Categories.Adjoint.Functorial", "HoTT.Categories.Adjoint.UniversalMorphisms", "HoTT.Categories.Cat", "HoTT.Categories.Category", "HoTT.Categories.Category.Sigma", "HoTT.Categories.Category.Subcategory", "HoTT.Categories.CategoryOfSections", "HoTT.Categories.Comma", "HoTT.Categories.ExponentialLaws", "HoTT.Categories.ExponentialLaws.Law1", "HoTT.Categories.ExponentialLaws.Law2", "HoTT.Categories.ExponentialLaws.Law3", "HoTT.Categories.ExponentialLaws.Law4", "HoTT.Categories.Functor", "HoTT.Categories.Functor.Composition", "HoTT.Categories.Functor.Composition.Functorial", "HoTT.Categories.Functor.Pointwise", "HoTT.Categories.Functor.Prod", "HoTT.Categories.FunctorCategory", "HoTT.Categories.Grothendieck", "HoTT.Categories.Grothendieck.ToSet", "HoTT.Categories.GroupoidCategory", "HoTT.Categories.InitialTerminalCategory", "HoTT.Categories.KanExtensions", "HoTT.Categories.LaxComma", "HoTT.Categories.Limits", "HoTT.Categories.NaturalTransformation", "HoTT.Categories.NaturalTransformation.Composition", "HoTT.Categories.Profunctor", "HoTT.Categories.Pseudofunctor", "HoTT.Categories.PseudonaturalTransformation", "HoTT.Categories.SetCategory", "HoTT.Categories.SetCategory.Functors", "HoTT.Categories.Structure", "HoTT.Colimits.Quotient", "HoTT.Homotopy.ClassifyingSpace", "HoTT.Homotopy.HSpace", "HoTT.Homotopy.Join", "HoTT.Pointed", "HoTT.Spaces.BAut.Bool", "HoTT.Spaces.BinInt", "HoTT.Spaces.Finite", "HoTT.Spaces.Nat", "HoTT.Spaces.No", "HoTT.Spaces.Pos", "HoTT.Tactics", "HoTT.Truncations", "HoTT.Types", "HoTT.WildCat"]);

// A reference preview is independent of Alectryon's proof-state selection.
// Look up the resolved anchor, never the (possibly abbreviated) visible name.
const readerVersion = new URL(document.currentScript.src, document.baseURI).search;
const previewCatalogs = new Map();
function previewCatalog(page) {
    if (!previewCatalogs.has(page)) {
        const path = page.replace(/\.html$/, '.previews.json');
        previewCatalogs.set(page, fetch(path).then(r => r.ok ? r.json() : null).catch(() => null));
    }
    return previewCatalogs.get(page);
}

function appendTerm(element, table, id) {
    for (const key of table.values[id]) {
        const part = typeof key === 'number' ? table.refs[key] : key;
        if (typeof part === 'string') element.append(part);
        else if (part[1] === null) {
            const local = document.createElement('span');
            local.textContent = part[0];
            local.dataset.local = part[2];
            element.append(local);
        } else {
            const link = document.createElement('a');
            link.textContent = part[0];
            link.href = part[1];
            element.append(link);
        }
    }
}

window.addEventListener('DOMContentLoaded', () => {
    const panel = document.createElement('aside');
    panel.id = 'reference-preview';
    panel.hidden = true;
    document.body.append(panel);
    let active, timer, highlighted = [];
    const occurrences = new Map();
    document.addEventListener('goal-display', hide);
    document.addEventListener('goal-printing', () => occurrences.clear());
    function indexLinks(scope) {
        for (const a of scope.querySelectorAll('a[href*="#"]:not(.source-line), [data-decl]')) {
            const url = a.href || new URL('#' + a.id, location.href).href;
            if (!occurrences.has(url)) occurrences.set(url, []);
            occurrences.get(url).push(a);
        }
    }
    document.addEventListener('goal-ready', event => {
        if (occurrences.size) indexLinks(event.target.querySelector('.alectryon-output'));
    });
    function highlight(target) {
        // Compare resolved destinations, not tokens with the same spelling.
        if (!occurrences.size) indexLinks(document.querySelector('pre.alectryon-io'));
        // The pinned and hover copies change independently of the source.
        const url = target.href || new URL('#' + target.id, location.href).href;
        highlighted = [...(occurrences.get(url) || [])];
        for (const a of document.querySelectorAll('.proof-state a[href], .proof-hover a[href]'))
            if (a.href === url) highlighted.push(a);
        for (const a of highlighted) a.classList.add('same-reference');
    }

    function hide() {
        clearTimeout(timer);
        panel.hidden = true;
        for (const a of highlighted) a.classList.remove('same-reference');
        highlighted = [];
        active = null;
    }

    let inference, loading;
    function field(id) {
        const pre = document.createElement('pre');
        // A single application can have dozens of inferred terms with
        // thousands of links each. Read only enough text for the summary.
        let prefix = '';
        for (const key of inference.values[id]) {
            prefix += typeof key === 'number' ? inference.refs[key][0] : key;
            if (prefix.length > 220) break;
        }
        if (prefix.length <= 220) {
            appendTerm(pre, inference, id);
            return pre;
        }
        const details = document.createElement('details');
        const summary = document.createElement('summary');
        summary.textContent = prefix.slice(0, 80) + '…';
        details.append(summary);
        details.ontoggle = () => {
            if (!details.open) return;
            details.ontoggle = null;
            appendTerm(pre, inference, id);
            details.append(pre);
        };
        return details;
    }

    function inferred(offset) {
        const items = inference?.entries[offset];
        if (!items) return;
        if (items[0].name) panel.append('Inferred arguments');
        for (const item of items) {
            const label = document.createElement('strong');
            label.textContent = item.name || (item.term === null ? 'Open at this step' : 'Inferred term');
            if (item.class) label.append(' · Typeclass');
            else if (item.name) label.append(' · Implicit');
            const row = document.createElement('p');
            row.append(label);
            if (item.term !== null) row.append(field(item.term));
            else if (item.name) row.append(' · Open at this step');
            row.append(item.expected ? 'Expected type' : 'Type', field(item.type));
            panel.append(row);
        }
    }

    function declaration(preview, page, anchor) {
        const heading = document.createElement('strong');
        heading.textContent = preview.name;
        const type = document.createElement('pre');
        type.textContent = preview.signature || preview.syntax || '';
        const doc = document.createElement('p');
        doc.textContent = preview.doc || '';
        const graph = document.createElement('a');
        graph.textContent = 'Dependencies · ' + page.slice(0, -5);
        graph.href = 'index.html#graph=' + encodeURIComponent(page + '#' + anchor);
        panel.replaceChildren(heading);
        if (preview.variants) {
            const mode = document.createElement('select');
            mode.setAttribute('aria-label', 'Signature display');
            mode.add(new Option('Default signature', ''));
            for (const label of Object.keys(preview.variants)) mode.add(new Option(label));
            mode.onchange = () => { type.textContent = preview.variants[mode.value] || preview.signature; };
            panel.append(' ', mode);
        }
        if (preview.signature || preview.syntax) panel.append(type, doc);
        if (preview.assumptions) {
            const assumptions = document.createElement('details');
            const summary = document.createElement('summary');
            summary.textContent = `Assumptions (${preview.assumptions.length})`;
            const list = document.createElement('pre');
            list.textContent = preview.assumptions.join('\n') || 'Closed under the global context';
            assumptions.append(summary, list);
            panel.append(assumptions);
        }
        if (preview.signature) panel.append(graph);
        const references = window.referenceButton(page, anchor, preview.name);
        references.addEventListener('click', hide);
        panel.append(' ', references);
    }

    async function show(target) {
        const url = new URL(target.href || location.href);
        const page = url.pathname.split('/').pop();
        const anchor = target.id || (target.href && decodeURIComponent(url.hash.slice(1)));
        if (url.origin !== location.origin || !page.endsWith('.html')) return;
        // Fetch the declaration and the calling module's inference data in parallel.
        const catalog = anchor && previewCatalog(page);
        if (target.dataset.inferred) {
            const file = location.pathname.replace(/\.html$/, '.inferred.json');
            loading ??= fetch(file + readerVersion).then(r => r.ok ? r.json() : null).catch(() => null);
            inference = await loading;
        }
        const preview = catalog && (await catalog)?.[anchor];
        if (target !== active) return;
        panel.replaceChildren();
        if (preview?.name) declaration(preview, page, anchor);
        if (target.dataset.inferred) inferred(target.dataset.inferred);
        if (!panel.childNodes.length) return;
        panel.hidden = false;
        panel.scrollTop = 0;
        const rect = target.getBoundingClientRect();
        const left = Math.min(rect.left, innerWidth - panel.offsetWidth - 16);
        const above = rect.top - panel.offsetHeight - 4;
        panel.style.left = Math.max(4, left) + 'px';
        panel.style.top = (above > 0 ? above : rect.bottom + 4) + 'px';
    }

    function enter(event) {
        if (event.target.closest('.source-line')) return;
        const target = event.target.closest('.alectryon-io a[href*="#"], [data-decl], [data-inferred]');
        if (!target) return;
        if (target === active && !panel.hidden) {
            clearTimeout(timer);
            return;
        }
        hide();
        active = target;
        timer = setTimeout(() => {
            show(target);
            highlight(target);
        }, 300);
    }
    function leave(event) {
        if (active?.contains(event.target) && !active.contains(event.relatedTarget)) {
            clearTimeout(timer);
            timer = setTimeout(hide, 180);
        }
    }
    document.addEventListener('mouseover', enter);
    document.addEventListener('mouseout', leave);
    document.addEventListener('focusin', enter);
    document.addEventListener('focusout', leave);
    document.addEventListener('keydown', e => { if (e.key === 'Escape') hide(); });
    window.addEventListener('hashchange', hide);
    document.addEventListener('scroll', event => {
        if (event.target !== panel) hide();
    }, true);
    panel.onmouseenter = () => clearTimeout(timer);
    panel.onmouseleave = hide;
});

// CI timings are independent of fcc. Match both the source and command ranges.
async function commandTimes() {
    const page = location.pathname.split('/').pop().replace(/\.html$/, '');
    const response = await fetch(`timings/${page}.json`);
    if (!response.ok) return;
    const {source, times} = await response.json();
    if (source === document.querySelector('meta[name="hott-source"]').content) return times;
}

let timingRequest;
const loadTimes = () => timingRequest ??= commandTimes().catch(() => null);
const elapsed = s => s < 1 ? `${Math.round(s * 1000)} ms` : `${s.toFixed(3)} s`;

function setupTimings(button, openCatalog) {
    const bytes = n => n < 1024 ? `${n} B` : n < 1048576 ? `${(n / 1024).toFixed(1)} KiB` : `${(n / 1048576).toFixed(1)} MiB`;
    const settings = document.querySelector('.reading-settings');
    settings.insertAdjacentHTML('beforeend', '<label><input type="checkbox" name="timings"> Show timings in source</label>');
    const overlay = settings.querySelector('[name=timings]');
    let rows, metric = 'time';
    async function load() {
        const times = await loadTimes();
        if (!rows) {
            rows = Array.from(document.querySelectorAll('[data-range]'), span => {
                const sample = times?.[span.dataset.range];
                // Older timing artifacts have only elapsed seconds.
                const [time, user, system] = Array.isArray(sample) ? sample : [sample];
                const allocated = span.hasAttribute('data-allocated') ? Number(span.dataset.allocated) : undefined;
                return {span, time, user, system, allocated};
            });
            if (!rows.some(row => row.time !== undefined)) metric = 'allocated';
        }
    }
    function showValues() {
        document.body.classList.toggle('show-timings', overlay.checked);
        if (!overlay.checked) return;
        const format = metric === 'allocated' ? bytes : elapsed;
        const max = rows.reduce((m, row) => Math.max(m, row[metric] || 0), 0) || 1;
        for (const row of rows) {
            const value = row[metric];
            if (value === undefined) delete row.span.dataset.timing;
            else {
                row.span.dataset.timing = format(value);
                row.span.style.setProperty('--heat', .55 * Math.sqrt(value / max));
            }
        }
    }
    overlay.onchange = async () => {
        try { localStorage.setItem('hott.reading.timings', String(overlay.checked)); } catch {}
        if (overlay.checked) await load();
        showValues();
    };
    try { overlay.checked = localStorage.getItem('hott.reading.timings') === 'true'; } catch {}
    if (overlay.checked) load().then(showValues);
    button.onclick = async () => {
        const list = openCatalog('Command hotspots');
        await load();
        list.innerHTML = `<select aria-label="Rank commands by">
            <option value="time">Real time</option>
            <option value="user">User CPU time</option>
            <option value="system">System CPU time</option>
            <option value="allocated">Largest allocations</option>
            </select> <label><input type="checkbox"> Show in source</label>
            <p></p><ol class="hotspots"></ol>`;
        const select = list.querySelector('select'), check = list.querySelector('input');
        const ranking = list.querySelector('ol');
        for (const option of select.options) option.disabled = !rows.some(row => row[option.value] !== undefined);
        select.value = metric;
        check.checked = overlay.checked;
        function render() {
            metric = select.value;
            const format = metric === 'allocated' ? bytes : elapsed;
            const ranked = rows.filter(row => row[metric] !== undefined).sort((a, b) => b[metric] - a[metric]);
            const sum = ranked.reduce((total, row) => total + row[metric], 0);
            const note = metric === 'allocated' ? 'fcc major-heap allocations (not peak or retained memory)' : `CI ${select.selectedOptions[0].textContent}`;
            list.querySelector('p').textContent = ranked.length
                ? `${note}: ${format(sum)} across ${ranked.length} commands. Showing the top 20 nonzero values.`
                : `No matching ${note} available.`;
            showValues();
            ranking.replaceChildren();
            for (const row of ranked.slice(0, 20)) {
                if (!row[metric]) break;
                const item = document.createElement('li');
                const link = document.createElement('a');
                link.href = '#' + row.span.id;
                link.textContent = `Line ${row.span.dataset.line}`;
                for (const [key, label] of [['time', 'real'], ['user', 'user'], ['system', 'system'], ['allocated', 'allocated']]) {
                    if (row[key] === undefined) continue;
                    const value = document.createElement(key === metric ? 'strong' : 'small');
                    value.textContent = ` · ${label} ${key === 'allocated' ? bytes(row[key]) : elapsed(row[key])}`;
                    link.append(value);
                }
                const code = document.createElement('code');
                code.textContent = row.span.textContent.trim().replace(/\s+/g, ' ').slice(0, 160);
                link.append(code);
                item.append(link);
                ranking.append(item);
            }
        }
        select.onchange = render;
        check.onchange = () => {
            overlay.checked = check.checked;
            overlay.onchange();
        };
        render();
    };
}

// Keep the same reading settings across the index and module pages. The site
// remains usable if the browser disallows persistent storage.
window.addEventListener('DOMContentLoaded', () => {
    const root = document.documentElement;
    const banner = document.querySelector('.alectryon-banner, header, main');
    if (!banner) return;
    const settings = document.createElement('details');
    settings.className = 'reading-settings';
    settings.innerHTML = `<summary>Appearance</summary>
        <label>Theme <select name="theme"><option>System</option><option>Light</option><option>Dark</option></select></label>
        <label>Text size <input type="range" name="size" min="80" max="160" step="5" value="100"></label>`;
    if (document.querySelector('.alectryon-root')) {
        settings.insertAdjacentHTML('beforeend',
            '<label class="pane-width">Goal width <input type="range" name="width" min="25" max="70" value="44"></label>');
    }
    banner.prepend(settings);
    const scheme = matchMedia('(prefers-color-scheme: dark)');
    function apply(control) {
        if (control.name === 'theme') {
            root.classList.toggle('hott-dark', control.value === 'Dark' ||
                (control.value === 'System' && scheme.matches));
        } else {
            root.style.setProperty('--reading-' + control.name, control.value + '%');
        }
    }
    for (const control of settings.querySelectorAll('select,input')) {
        const key = 'hott.reading.' + control.name;
        try { control.value = localStorage.getItem(key) || control.value; } catch {}
        control.oninput = () => {
            apply(control);
            try { localStorage.setItem(key, control.value); } catch {}
        };
        apply(control);
    }
    scheme.addEventListener('change', () => apply(settings.querySelector('select')));
});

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

// Shared by the library home and the module browser. Load declarations only
// when the reader uses search; modules come from the existing navigation.
function setupSearch(lookup, open) {
    const search = lookup.querySelector('input');
    const results = lookup.querySelector('[aria-live]');
    function entry(module, label, anchor) {
        return {module, label, anchor, key: label.toLowerCase()};
    }
    const entries = [];
    let status = 'Loading declarations…';
    let requested = false;

    // Exact, prefix and substring matches precede ordered subsequences.
    // Prefer shorter gaps so e.g. 'abelind' finds 'Abel_ind' near the top.
    function score(name, q) {
        if (name === q) return 0;
        if (name.startsWith(q)) return 1;
        if (name.includes(q)) return 2;
        let pos = 0;
        for (const c of q) {
            const next = name.indexOf(c, pos);
            if (next < 0) return Infinity;
            pos = next + c.length;
        }
        return 3 + pos - q.length;
    }

    function filter() {
        const q = search.value.trim().toLowerCase();
        results.replaceChildren();
        if (!q) return;
        if (!requested) {
            requested = true;
            const script = document.createElement('script');
            script.src = 'symbols.js' + explorerVersion;
            script.onerror = () => {
                status = 'Cannot load declarations. Try the declarations index.';
                filter();
            };
            document.head.append(script);
        }
        const matches = [];
        for (const item of entries) {
            const rank = score(item.key, q);
            if (Number.isFinite(rank)) matches.push({item, rank});
        }
        matches.sort((a, b) => a.rank - b.rank || a.item.label.length - b.item.label.length);
        const graph = lookup.closest('#graph');
        for (const {item: {module, label, anchor}} of matches.slice(0, 50)) {
            const href = module + '.html' + (anchor === undefined ? '' : '#' + anchor);
            const a = document.createElement('a');
            a.href = graph ? '#graph=' + encodeURIComponent(href) : href;
            a.textContent = label;
            const info = document.createElement('small');
            info.textContent = anchor === undefined ? 'Module' : module;
            a.append(info);
            results.append(a);
        }
        if (!results.childElementCount) results.textContent = status;
    }

    window.loadSymbolGroups = symbols => {
        for (const [module, group] of Object.entries(symbols)) {
            for (const item of group) {
                const [anchor, label] = Array.isArray(item) ? item : [item, item];
                entries.push(entry(module, label, anchor));
            }
        }
        status = 'No matches';
        filter();
    };
    lookup.hidden = false;
    search.oninput = filter;
    search.onkeydown = e => {
        if (e.key === 'Enter') results.querySelector('a')?.click();
        if (e.key === 'Escape') search.blur();
    };
    document.addEventListener('keydown', e => {
        if ((e.ctrlKey || e.metaKey) && e.key.toLowerCase() === 'k') {
            e.preventDefault();
            open();
            search.focus();
            search.select();
        }
    });
    // A module page can accept input before its drawer tree arrives. Keep
    // modules first for tied scores regardless of the order of the requests.
    return modules => {
        entries.unshift(...modules.map(name => entry(name, name)));
        if (search.value) filter();
    };
}

// Carry the deployment's cache key to dynamically loaded explorer assets.
const explorerVersion = new URL(document.currentScript.src).search;
if (document.getElementById('lookup')) {
    const modules = Array.from(document.querySelectorAll('#browse a'), a => a.getAttribute('href').slice(0, -5));
    const addModules = setupSearch(document.getElementById('lookup'), () => {});
    addModules(modules);

    // Search uses the existing module tree. Only the graph needs the import
    // edges, source digests and viewer code, including on a direct deep link.
    document.getElementById('explore').hidden = false;
    function loadGraph() {
        if (location.hash !== '#graph' && !location.hash.startsWith('#graph=')) return;
        window.removeEventListener('hashchange', loadGraph);
        const style = document.createElement('link');
        style.id = 'graph-style';
        style.rel = 'stylesheet';
        style.onerror = () => { document.getElementById('explore').textContent = 'Graph unavailable'; };
        style.href = 'graph.css' + explorerVersion;
        document.head.append(style);
        for (const src of ['modules.js', 'graph-layout.js', 'graph.js']) {
            const script = document.createElement('script');
            script.async = false; // Fetch together, execute in order.
            script.src = src + explorerVersion;
            script.onerror = () => {
                document.getElementById('explore').textContent = 'Graph unavailable';
            };
            document.head.append(script);
        }
    }
    window.addEventListener('hashchange', loadGraph);
    loadGraph();
    if (location.hash.startsWith('#global_')) location.replace('symbols.html' + location.hash);
    if (location.pathname.endsWith('/toc.html') && !location.hash) location.replace('#browse');
}

// Neither the drawer nor the signatures list participates in Alectryon's
// source/goal split. In particular, opening either must not reflow the proof.
window.addEventListener('DOMContentLoaded', () => {
    const root = document.querySelector('.alectryon-root');
    if (!root) return;
    const page = decodeURIComponent(location.pathname.split('/').pop());
    const name = page.replace(/\.html$/, '');
    const bar = document.createElement('nav');
    bar.id = 'hott-navigation';
    bar.innerHTML = `<button aria-controls="hott-browser" aria-expanded="false">Modules</button>
        <span class="crumbs"><a href="index.html">HoTT</a></span>
        <button>Signatures</button><button>Imports</button><button title="Command times and allocation hotspots">Timings</button>
        <button>Search <kbd>Ctrl+K</kbd></button>`;
    root.prepend(bar);
    const [toggle, signatures, dependencies, timings, search] = bar.querySelectorAll('button');
    setupTimings(timings, openCatalog);
    const crumbs = bar.querySelector('.crumbs');
    let prefix = 'HoTT';
    for (const part of name.split('.').slice(1)) {
        prefix += '.' + part;
        const linked = prefix === name || parentModules.has(prefix);
        const link = document.createElement(linked ? 'a' : 'span');
        if (linked) link.href = prefix + '.html';
        link.textContent = part;
        crumbs.append(' / ', link);
    }
    const drawer = document.createElement('aside');
    drawer.id = 'hott-browser';
    drawer.hidden = true;
    drawer.innerHTML = `<header><a href="index.html">HoTT library</a><a>GitHub source</a>
        <button aria-label="Close module browser">×</button></header>
        <div hidden><input type="search" aria-label="Search modules and declarations" placeholder="Search modules and declarations">
        <div aria-live="polite"></div></div>
        <nav aria-label="Modules"><a href="index.html#browse">Browse all modules</a> · <a href="symbols.html">Declarations</a></nav>`;
    drawer.querySelector('a:not([href])').href = sourceUrl(name);
    document.body.append(drawer);
    const tree = drawer.querySelector('nav');
    const narrow = matchMedia('(max-width: 50rem)');
    let requested = false;
    function show(open) {
        drawer.hidden = !open;
        toggle.setAttribute('aria-expanded', open);
        if (open && !requested) {
            requested = true;
            const script = document.createElement('script');
            script.src = 'browser.js' + readerVersion;
            script.onerror = () => { requested = false; };
            document.head.append(script);
        }
        if (open) tree.querySelector('[aria-current]')?.scrollIntoView({block: 'nearest'});
        if (!narrow.matches) {
            try { sessionStorage.setItem('hott-browser-open', String(open)); } catch {}
        }
    }
    toggle.onclick = () => show(drawer.hidden);
    drawer.querySelector('button').onclick = () => { show(false); toggle.focus(); };
    drawer.addEventListener('click', e => {
        if (e.target.closest('a') && narrow.matches) show(false);
    });
    document.addEventListener('keydown', e => {
        if (e.key === 'Escape' && !drawer.hidden && !document.querySelector('dialog[open]')) {
            show(false);
            toggle.focus();
        }
    });

    const dialog = document.createElement('dialog');
    dialog.id = 'hott-catalog';
    dialog.innerHTML = `<header><strong></strong><button>Close</button></header><div></div>`;
    document.body.append(dialog);
    dialog.querySelector('button').onclick = () => dialog.close();
    dialog.addEventListener('click', e => { if (e.target.closest('a')) dialog.close(); });
    function openCatalog(title) {
        dialog.querySelector('strong').textContent = title;
        const list = document.createElement('div');
        dialog.querySelector('div').replaceWith(list);
        list.textContent = 'Loading…';
        if (!dialog.open) dialog.showModal();
        dialog.scrollTop = 0;
        return list;
    }

    // Load the same direct edges as the graph, only if requested. Do not
    // embed reverse imports into each module's independently cached HTML.
    let modulesReady;
    dependencies.onclick = async () => {
        const list = openCatalog(name + ' · Dependencies');
        modulesReady ??= new Promise(resolve => {
            const script = document.createElement('script');
            script.src = 'modules.js';
            script.onload = () => resolve(imports);
            script.onerror = () => resolve(null);
            document.head.append(script);
        });
        const edges = await modulesReady;
        if (!edges?.[name]) {
            list.textContent = 'Imports unavailable.';
            return;
        }
        const graph = document.createElement('a');
        graph.href = 'index.html#graph=' + encodeURIComponent(page);
        graph.textContent = 'Explore dependency graph';
        list.replaceChildren(graph);
        function group(title, modules) {
            const heading = document.createElement('h3');
            heading.textContent = `${title} (${modules.length})`;
            list.append(heading);
            for (const module of modules) {
                const link = document.createElement('a');
                link.href = module + '.html';
                link.textContent = module;
                list.append(link, document.createElement('br'));
            }
        }
        group('Imports', edges[name]);
        group('Imported by', Object.keys(edges).filter(module => edges[module].includes(name)));
    };

    function sourceUrl(module) {
        const path = module.replace(/^HoTT\.Contrib\./, 'contrib/').replace(/^HoTT\./, 'theories/');
        return githubSource + path.replaceAll('.', '/') + '.v';
    }

    // Reverse links are indexed by the resolved anchor, never a printed name.
    window.referenceButton = (target, anchor, label) => {
        const button = document.createElement('button');
        button.textContent = 'Find all references';
        button.onclick = async () => {
            const list = openCatalog(label + ' · Source references');
            const path = target.replace(/\.html$/, '.references.json');
            const data = await fetch(path).then(r => r.ok ? r.json() : null).catch(() => null);
            if (!list.isConnected || !dialog.open) return;
            const groups = Object.entries(data?.[anchor] || {});
            list.replaceChildren();
            if (!groups.length) list.textContent = data ? 'No linked source commands.' : 'References unavailable.';
            for (const [module, steps] of groups) {
                const group = document.createElement('details');
                const summary = document.createElement('summary');
                summary.textContent = `${module} (${steps.length})`;
                group.open = groups.length < 6 || module === name;
                group.append(summary);
                // Common declarations have thousands of references. Build
                // line links only for modules the reader actually opens.
                group.ontoggle = () => {
                    if (!group.open) return;
                    group.ontoggle = null;
                    for (const [offset, line] of steps) {
                        const use = document.createElement('a');
                        use.href = `${module}.html#step-${offset}`;
                        use.textContent = `Line ${line}`;
                        group.append(use);
                        const github = document.createElement('a');
                        github.href = sourceUrl(module) + '#L' + line;
                        github.textContent = 'GitHub';
                        group.append(' · ', github, document.createElement('br'));
                    }
                };
                list.append(group);
            }
        };
        return button;
    };
    signatures.onclick = async () => {
        const list = openCatalog(name + ' · Signatures');
        const catalog = await previewCatalog(page);
        list.replaceChildren();
        for (const [id, entry] of Object.entries(catalog || {})) {
            if (!entry.signature) continue;
            const a = document.createElement('a');
            a.href = '#' + id;
            a.textContent = entry.name;
            const type = document.createElement('pre');
            type.textContent = entry.signature;
            list.append(a, ' ', window.referenceButton(page, id, entry.name), type);
        }
        if (!list.childElementCount) list.textContent = catalog ? 'No signatures in this module.' : 'Signatures unavailable.';
    };

    // Follow named Rocq sections; between sections show the latest doc heading.
    const markers = [];
    const sections = [];
    let heading;
    for (const mark of root.querySelectorAll('.hott-doc [role=heading], .alectryon-input .kn')) {
        if (mark.hasAttribute('role')) heading = mark;
        else if (mark.textContent === 'Section') sections.push(mark.parentElement.querySelector('[id]'));
        else if (mark.textContent === 'End' && sections.at(-1)?.textContent === mark.nextElementSibling?.textContent) sections.pop();
        else continue;
        markers.push({mark, section: sections.at(-1) || heading});
    }
    const section = document.createElement('a');
    section.hidden = true;
    crumbs.append(section);
    crumbs.scrollLeft = crumbs.scrollWidth;
    let current;
    function updateSection() {
        const top = bar.getBoundingClientRect().bottom + 60;
        const next = markers.findLast(({mark}) => mark.getClientRects().length && mark.getBoundingClientRect().top <= top)?.section;
        if (current === next) return;
        current = next;
        section.hidden = !next;
        if (next) {
            section.href = '#' + next.id;
            section.textContent = ' / ' + next.textContent.trim();
        }
        crumbs.scrollLeft = crumbs.scrollWidth;
    }
    window.addEventListener('scroll', updateSection);
    window.addEventListener('resize', updateSection);
    updateSection();

    // Only a visible drawer needs the home page tree. Until it arrives (or
    // if the script is unavailable), leave the two static indexes accessible.
    function openSearch() {
        dialog.close();
        show(true);
    }
    const addModules = setupSearch(drawer.querySelector('div'), openSearch);
    window.loadBrowser = html => {
        tree.innerHTML = html;
        const modules = [];
        for (const link of tree.querySelectorAll('a')) {
            const href = link.getAttribute('href');
            modules.push(href.slice(0, -5));
            if (href !== page) continue;
            link.setAttribute('aria-current', 'page');
            for (let parent = link.parentElement; parent !== tree; parent = parent.parentElement) {
                if (parent.matches('details')) parent.open = true;
            }
        }
        addModules(modules);
        if (!drawer.hidden) tree.querySelector('[aria-current]')?.scrollIntoView({block: 'nearest'});
    };
    search.onclick = () => {
        openSearch();
        drawer.querySelector('input').focus();
    };
    try {
        if (!narrow.matches && sessionStorage.getItem('hott-browser-open') === 'true') show(true);
    } catch {}
});
