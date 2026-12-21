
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
