// Both graphs use page-relative URLs as identities. A selection is a normal
// fragment URL, so Back and Forward retrace the exploration.
const graph = document.getElementById('graph');
const canvas = document.getElementById('canvas');
const diagram = document.getElementById('diagram');
const picker = document.getElementById('picker');
const core = document.getElementById('core');
const current = document.getElementById('current');
const trace = document.getElementById('trace');
const destination = document.getElementById('destination');
const route = document.getElementById('route');
const homeModule = 'HoTT.Basics.PathGroupoids.html';
let moduleNodes, declarationNodes, nodes;

function reverseEdges(nodes) {
    for (const [url, node] of nodes) {
        for (const [dep, flags] of node.deps) nodes.get(dep).users.set(url, flags);
    }
}

function loadModules() {
    // Match CORE_VFILES in Makefile.coq.local-late.
    const included = name => !core.checked || !/^HoTT\.(Categories|Contrib)(\.|$)/.test(name);
    moduleNodes = new Map();
    picker.replaceChildren(new Option('Switch to the imports of a module…', ''));
    picker.firstChild.disabled = true;
    for (const name of Object.keys(imports).filter(included)) {
        const deps = new Map(imports[name].filter(included).map(dep => [dep + '.html', 0]));
        moduleNodes.set(name + '.html', {name, deps, users: new Map()});
        picker.add(new Option(name, name + '.html'));
    }
    reverseEdges(moduleNodes);
}

// The much larger declaration graph loads only on demand.
function loadDeclarations(rows) {
    declarationNodes = new Map(rows.map(([url, name, kind, count, edges]) => [url, {
        name, kind, count, users: new Map(),
        // Low bits: type (1), body (2), or both (3). Imports use 0.
        deps: new Map(edges.map(edge => [rows[edge >>> 2][0], edge & 3])),
        qualified: url.split('.html')[0] + '.' + name
    }]));
    reverseEdges(declarationNodes);
    if (canvas.hidden) navigate();
}

function graphLink(url) {
    return '#graph=' + encodeURIComponent(url);
}

const metric = document.getElementById('metric');
const metricStatus = document.getElementById('metric-status');
let totals, request;
function colour(a, node) {
    if (!metric.checked) {
        delete a.dataset.metric;
        return;
    }
    // Time is the sum of Rocq command durations, not the job's wall time.
    const [digest, seconds] = totals?.[node.name] || [];
    const value = node.kind ? node.count : digest === digests[node.name] ? seconds : null;
    if (value == null) {
        a.dataset.metric = 'Unavailable';
        a.style.removeProperty('--intensity');
        return;
    }
    a.dataset.metric = node.kind ? `${value} assumptions` : `${value.toFixed(3)} s`;
    a.style.setProperty('--intensity', Math.min(1, Math.log2(1 + value) / 4));
}

async function updateColours() {
    if (metric.checked && nodes === moduleNodes && !totals) {
        metricStatus.textContent = 'Loading timings…';
        request ??= fetch('timings/totals.json').then(r => r.ok ? r.json() : {}).catch(() => ({}));
        totals = await request;
    }
    metricStatus.textContent = metric.checked && nodes === moduleNodes && !Object.keys(totals || {}).length
        ? 'No timed build available' : '';
    if (!canvas.hidden) {
        for (const a of diagram.querySelectorAll('a[data-node]')) colour(a, nodes.get(a.dataset.node));
    }
}
metric.onchange = updateColours;

function label(a, url) {
    const node = nodes.get(url);
    a.href = a === current ? url : graphLink(url);
    a.textContent = node.name + (a === current ? ' ↗' : '');
    a.title = node.qualified || node.name;
    a.dataset.kind = node.kind || '';
    a.dataset.node = url;
    colour(a, node);
    a.classList.toggle('on-path', selectedPath.has(a.hash));
}

// Never render an entire high-fanout neighbourhood (e.g. users of paths).
// Each branch owns its page and creates its children only on expansion.
function branch(list, urls, direction, start = 0) {
    const size = 8;
    list.replaceChildren();
    if (urls.length > size) {
        const pager = document.createElement('div');
        const previous = document.createElement('button');
        const next = document.createElement('button');
        previous.textContent = 'Previous';
        next.textContent = 'Next';
        previous.disabled = !start;
        next.disabled = start + size >= urls.length;
        const page = document.createElement('input');
        page.type = 'number';
        page.ariaLabel = 'Page';
        page.min = 1;
        page.max = Math.ceil(urls.length / size);
        page.value = start / size + 1;
        page.onchange = () => {
            if (page.value && page.checkValidity()) branch(list, urls, direction, (page.value - 1) * size);
        };
        previous.onclick = () => branch(list, urls, direction, start - size);
        next.onclick = () => branch(list, urls, direction, start + size);
        pager.append(previous, page, ` of ${page.max} `, next);
        list.append(pager);
    }
    for (const url of urls.slice(start, start + size)) {
        const row = document.createElement('div');
        const a = document.createElement('a');
        label(a, url);
        row.append(a);
        const children = [...nodes.get(url)[direction].keys()];
        if (children.length) {
            const toggle = document.createElement('button');
            const subtree = document.createElement('div');
            subtree.className = 'branch';
            toggle.title = `${direction === 'users' ? 'Users' : 'Dependencies'} of ${a.title}`;
            toggle.textContent = '+' + children.length;
            toggle.ariaExpanded = 'false';
            toggle.onclick = () => {
                const open = !subtree.childElementCount;
                if (open) branch(subtree, children, direction);
                else subtree.replaceChildren();
                toggle.ariaExpanded = String(open);
                toggle.textContent = (open ? '−' : '+') + children.length;
                row.scrollIntoView({block: 'nearest', inline: 'nearest'});
            };
            row.append(toggle, subtree);
        }
        list.append(row);
    }
}

// Breadth first, recording one predecessor per visited node (including in
// cyclic declarations). Do not mix directions: siblings aren't dependencies.
function shortestPath(from, to) {
    const parent = new Map([[from, null]]);
    const queue = [from];
    for (const url of queue) {
        if (url === to) {
            const path = [];
            for (let u = to; u; u = parent.get(u)) path.push(u);
            return path.reverse();
        }
        for (const dep of nodes.get(url).deps.keys()) {
            if (parent.has(dep)) continue;
            parent.set(dep, url);
            queue.push(dep);
        }
    }
}

// Keep the full chain visible even if some branches are collapsed or paged.
const selectedPath = new Set();
function highlight(path = []) {
    selectedPath.clear();
    for (const url of path) selectedPath.add(graphLink(url));
    for (const a of diagram.querySelectorAll('a'))
        a.classList.toggle('on-path', selectedPath.has(a.hash));
}

destination.oninput = () => {
    highlight();
    const targets = document.getElementById('targets');
    const query = destination.value.trim().toLowerCase();
    targets.replaceChildren();
    route.replaceChildren();
    if (!query) return;
    for (const {name, qualified} of declarationNodes.values()) {
        if (name.toLowerCase().startsWith(query) || qualified.toLowerCase().startsWith(query))
            targets.append(new Option(name, qualified));
        if (targets.childElementCount === 30) break;
    }
};
trace.onsubmit = event => {
    event.preventDefault();
    const query = destination.value.trim();
    const matches = [...nodes].filter(([, n]) => n.name === query || n.qualified === query);
    if (matches.length !== 1) {
        route.textContent = matches.length ? 'Choose a fully qualified name.' : 'Unknown declaration.';
        return;
    }
    const from = current.getAttribute('href');
    const to = matches[0][0];
    const path = shortestPath(from, to) || shortestPath(to, from);
    highlight(path);
    route.textContent = path ? 'Shortest path: ' : 'No directed path in the available declarations.';
    for (const url of path || []) {
        const a = document.createElement('a');
        label(a, url);
        if (url !== path[0]) route.append(' → ');
        route.append(a);
    }
};

function centre() {
    canvas.scrollLeft = current.offsetLeft + (current.offsetWidth - canvas.clientWidth) / 2;
    canvas.scrollTop = current.offsetTop + (current.offsetHeight - canvas.clientHeight) / 2;
}

// Optional same-origin source reader. Keep the top-level fragment as the
// single history entry and leave modified clicks and proof controls alone.
const sync = document.getElementById('sync');
const sourceView = document.getElementById('source-view');
sync.parentElement.hidden = location.protocol === 'file:';
function followSource() {
    sourceView.hidden = !sync.checked || canvas.hidden;
    if (!sourceView.hidden) {
        sourceView.contentWindow.location.replace(current.href);
        canvas.scrollIntoView();
    }
}
function requestDeclarations() {
    if (document.getElementById('declarations')) return;
    const script = document.createElement('script');
    script.id = 'declarations';
    script.src = 'declarations.js';
    script.onerror = () => {
        script.remove();
        document.getElementById('graph-status').textContent = 'Declaration graph unavailable.';
    };
    document.head.append(script);
}
sync.onchange = () => {
    if (sync.checked) requestDeclarations();
    followSource();
    centre();
};
sourceView.onload = () => {
    const doc = sourceView.contentDocument;
    if (!doc) return;
    doc.addEventListener('click', event => {
        if (event.button || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
        const link = event.target.closest('a[href], [data-decl]');
        if (!link) return;
        const url = new URL(link.href || doc.URL);
        if (url.origin !== location.origin) return;
        const page = url.pathname.split('/').pop();
        if (page === 'index.html') link.target = '_top';
        if (!page.endsWith('.html') || !Object.hasOwn(imports, page.slice(0, -5))) return;
        const hash = link.href ? decodeURIComponent(url.hash) : '#' + link.id;
        // Until membership is known, let the source viewer follow the link.
        if (hash && !declarationNodes?.has(page + hash)) return;
        event.preventDefault();
        location.hash = graphLink(page + hash);
    });
};

function navigate() {
    const deepLink = location.hash.startsWith('#graph=');
    if (!deepLink && location.hash !== '#graph') return;
    graph.hidden = false;
    graph.scrollIntoView();
    let url = picker.value || homeModule;
    if (deepLink) {
        try { url = decodeURIComponent(location.hash.slice(7)); }
        catch { url = ''; }
    }
    const declaration = url.includes('#');
    const status = document.getElementById('graph-status');
    canvas.hidden = trace.hidden = sourceView.hidden = true;
    if (declaration && !declarationNodes) {
        status.textContent = 'Loading declaration dependencies…';
        requestDeclarations();
        return;
    }
    if (!declaration && core.checked && !moduleNodes.has(url)) {
        core.checked = false;
        loadModules();
    }
    nodes = declaration ? declarationNodes : moduleNodes;
    const node = nodes.get(url);
    picker.value = declaration ? '' : url;
    if (!node) {
        status.textContent = 'No dependency data for this selection.';
        return;
    }
    const mode = declaration ? 'declaration' : 'module';
    if (metric.dataset.mode !== mode) metric.checked = false;
    metric.dataset.mode = mode;
    trace.hidden = !declaration;
    document.getElementById('metric-name').textContent = declaration ? 'Colour by assumptions' : 'Colour by command time';
    metricStatus.textContent = '';
    selectedPath.clear();
    trace.reset();
    document.getElementById('targets').replaceChildren();
    route.replaceChildren();
    canvas.hidden = false;
    label(current, url);
    const [left, right] = declaration ? ['Used by', 'Uses'] : ['Imported by', 'Imports'];
    status.textContent = `${left}: ${node.users.size} · ${right}: ${node.deps.size}`;
    branch(document.getElementById('users'), [...node.users.keys()], 'users');
    branch(document.getElementById('dependencies'), [...node.deps.keys()], 'deps');
    followSource();
    centre();
}

loadModules();
picker.value = homeModule;
picker.onchange = () => { location.hash = graphLink(picker.value); };
core.onchange = () => {
    const url = picker.value;
    loadModules();
    if (url && !moduleNodes.has(url)) location.hash = graphLink(homeModule);
    else navigate();
};
window.addEventListener('hashchange', navigate);
navigate();

// Use native scrolling for wheels and touch, and allow dragging the canvas.
let drag;
canvas.onpointerdown = e => {
    if (e.pointerType !== 'mouse' || e.button !== 0 || e.target.closest('a, button, input')) return;
    canvas.setPointerCapture(e.pointerId);
    drag = {x: canvas.scrollLeft + e.clientX, y: canvas.scrollTop + e.clientY};
};
canvas.onpointermove = e => {
    if (drag) canvas.scrollTo(drag.x - e.clientX, drag.y - e.clientY);
};
canvas.onlostpointercapture = () => { drag = null; };
document.getElementById('zoom').oninput = e => {
    diagram.style.fontSize = e.target.value + '%';
    centre();
};
document.getElementById('centre').onclick = centre;
