// Modules are available immediately; load the larger symbol list on demand.
const search = document.getElementById('search');
const results = document.getElementById('results');
const entries = Object.keys(imports).map(name => [name + '.html', name]);
let loaded = false;

function filter() {
    const q = search.value.trim().toLowerCase();
    results.replaceChildren();
    if (!q) return;
    const matches = [[], [], []];
    for (const [href, label] of entries) {
        const name = label.toLowerCase();
        if (!name.includes(q)) continue;
        matches[name === q ? 0 : name.startsWith(q) ? 1 : 2].push([href, label]);
    }
    for (const [href, label] of matches.flat().slice(0, 50)) {
        const a = document.createElement('a');
        a.href = href;
        a.textContent = label;
        const info = document.createElement('small');
        info.textContent = href.includes('#') ? href.split('.html')[0] : 'Module';
        a.append(info);
        results.append(a);
    }
    if (!results.childElementCount) results.textContent = loaded ? 'No matches' : 'Loading declarations…';
}

function loadSymbols(symbols) {
    entries.push(...symbols);
    loaded = true;
    filter();
}

function load() {
    const script = document.createElement('script');
    script.src = 'symbols.js';
    script.onerror = () => { results.textContent = 'Cannot load declarations. Try the declarations index.'; };
    document.head.append(script);
}

document.getElementById('lookup').hidden = false;
search.addEventListener('focus', load, {once: true});
search.oninput = filter;
search.onkeydown = e => { if (e.key === 'Enter') results.querySelector('a')?.click(); };
document.addEventListener('keydown', e => {
    if ((e.ctrlKey || e.metaKey) && e.key === 'k') {
        e.preventDefault();
        search.focus();
    }
});
if (location.hash.startsWith('#global_')) location.replace('symbols.html' + location.hash);
if (location.pathname.endsWith('/toc.html') && !location.hash) location.replace('#browse');
