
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
