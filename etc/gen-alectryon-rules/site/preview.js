
// A reference preview is independent of Alectryon's proof-state selection.
// Look up the resolved anchor, never the (possibly abbreviated) visible name.
window.addEventListener('DOMContentLoaded', () => {
    const panel = document.createElement('aside');
    panel.id = 'reference-preview';
    panel.hidden = true;
    document.body.append(panel);
    const cache = new Map();
    let active, timer, highlighted = [];
    const occurrences = new Map();
    function highlight(target) {
        // Compare resolved destinations, not tokens with the same spelling.
        if (!occurrences.size) {
            for (const a of document.querySelectorAll('.alectryon-io a[href*="#"], [data-decl]')) {
                const url = a.href || new URL('#' + a.id, location.href).href;
                if (!occurrences.has(url)) occurrences.set(url, []);
                occurrences.get(url).push(a);
            }
        }
        highlighted = occurrences.get(target.href || new URL('#' + target.id, location.href).href) || [];
        for (const a of highlighted) a.classList.add('same-reference');
    }

    function hide() {
        clearTimeout(timer);
        panel.hidden = true;
        for (const a of highlighted) a.classList.remove('same-reference');
        highlighted = [];
        active = null;
    }

    async function show(target) {
        const url = new URL(target.href || location.href);
        const page = url.pathname.split('/').pop();
        const anchor = target.id || decodeURIComponent(url.hash.slice(1));
        if (!anchor || url.origin !== location.origin || !page.endsWith('.html')) return;
        if (!cache.has(page)) {
            const path = page.replace(/\.html$/, '.previews.json');
            cache.set(page, fetch(path).then(r => r.ok ? r.json() : null).catch(() => null));
        }
        const preview = (await cache.get(page))?.[anchor];
        if (target !== active || !preview?.signature) return;
        const heading = document.createElement('strong');
        heading.textContent = preview.name;
        const type = document.createElement('pre');
        type.textContent = preview.signature;
        const doc = document.createElement('p');
        doc.textContent = preview.doc || '';
        const graph = document.createElement('a');
        graph.textContent = 'Dependencies · ' + page.slice(0, -5);
        graph.href = 'index.html#graph=' + encodeURIComponent(page + '#' + anchor);
        panel.replaceChildren(heading, type, doc);
        if (preview.assumptions) {
            const assumptions = document.createElement('details');
            const summary = document.createElement('summary');
            summary.textContent = `Assumptions (${preview.assumptions.length})`;
            const list = document.createElement('pre');
            list.textContent = preview.assumptions.join('\n') || 'Closed under the global context';
            assumptions.append(summary, list);
            panel.append(assumptions);
        }
        panel.append(graph);
        panel.hidden = false;
        panel.scrollTop = 0;
        const rect = target.getBoundingClientRect();
        const left = Math.min(rect.left, innerWidth - panel.offsetWidth - 16);
        const above = rect.top - panel.offsetHeight - 4;
        panel.style.left = Math.max(4, left) + 'px';
        panel.style.top = (above > 0 ? above : rect.bottom + 4) + 'px';
    }

    function enter(event) {
        const target = event.target.closest('.alectryon-io a[href*="#"], [data-decl]');
        if (!target) return;
        if (target === active && !panel.hidden) {
            clearTimeout(timer);
            return;
        }
        hide();
        active = target;
        timer = setTimeout(() => {
            highlight(target);
            show(target);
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
