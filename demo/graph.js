// Page-relative URLs identify nodes. Only a change of focus navigates;
// inspection, filtering and expansion are local to this neighbourhood.
const byId = id => document.getElementById(id);
const graph = byId('graph');
const workspace = byId('workspace');
const canvas = byId('canvas');
const diagram = byId('diagram');
const picker = byId('picker');
const core = byId('core');
const trace = byId('trace');
const destination = byId('destination');
const route = byId('route');
const inspector = byId('inspector');
const zoom = byId('zoom');
const homeModule = 'HoTT.Basics.PathGroupoids.html';
let moduleNodes, declarationNodes, nodes, root, selected, scene;

function loadModules() {
    // Match CORE_VFILES in Makefile.coq.local-late.
    const included = name => !core.checked || !/^HoTT\.(Categories|Contrib)(\.|$)/.test(name);
    moduleNodes = new Map();
    picker.replaceChildren(new Option('Module imports…', ''));
    picker.firstChild.disabled = true;
    for (const name of Object.keys(imports).filter(included)) {
        const deps = imports[name].filter(included).map(dep => [dep + '.html', 0]);
        moduleNodes.set(name + '.html', {name, deps, users: []});
        picker.add(new Option(name, name + '.html'));
    }
    for (const [url, node] of moduleNodes)
        for (const [dep] of node.deps) moduleNodes.get(dep).users.push([url, 0]);
}

// Keep both directions packed. Most of the 200k+ edges are never viewed;
// only resolve their URLs when walking a path or opening a neighbourhood.
let declarationURLs;
function loadDeclarationEdges(rows) {
    declarationURLs = rows.map(row => row[0]);
    const users = rows.map(() => []);
    declarationNodes = new Map(rows.map(([url, name, kind, count, deps], i) => {
        // Low bits: type (1), body (2), or both (3). Imports use 0.
        for (const edge of deps) users[edge >>> 2].push((i << 2) | (edge & 3));
        return [url, {name, kind, count, deps, users: users[i], qualified: url.split('.html')[0] + '.' + name}];
    }));
    if (workspace.hidden) navigate();
}

function* neighbours(url, side) {
    const edges = nodes.get(url)[side];
    if (nodes === moduleNodes) yield* edges;
    else for (const edge of edges) yield [declarationURLs[edge >>> 2], edge & 3];
}

function graphLink(url) {
    return '#graph=' + encodeURIComponent(url);
}

function element(tag, text) {
    const el = document.createElement(tag);
    if (text != null) el.textContent = text;
    return el;
}

function link(text, href) {
    const a = element('a', text);
    a.href = href;
    return a;
}

const metric = byId('metric');
const metricStatus = byId('metric-status');
let totals, request;
function colour(card, node) {
    const caption = card.querySelector(':scope > div small');
    if (!metric.checked) {
        caption.textContent = card.dataset.kind;
        delete card.dataset.metric;
        return;
    }
    // Time is the sum of Rocq command durations, not the job's wall time.
    const [digest, seconds] = totals?.[node.name] || [];
    const value = node.kind ? node.count : digest === digests[node.name] ? seconds : null;
    if (value == null) {
        caption.textContent = card.dataset.metric = 'Unavailable';
        card.style.removeProperty('--intensity');
        return;
    }
    caption.textContent = card.dataset.metric = node.kind ? `${value} assumptions` : `${value.toFixed(3)} s`;
    card.style.setProperty('--intensity', Math.min(1, Math.log2(1 + value) / 4));
}

async function updateColours() {
    if (metric.checked && nodes === moduleNodes && !totals) {
        metricStatus.textContent = 'Loading timings…';
        request ??= fetch('timings/totals.json').then(r => r.ok ? r.json() : {}).catch(() => ({}));
        totals = await request;
    }
    metricStatus.textContent = metric.checked && nodes === moduleNodes && !Object.keys(totals || {}).length
        ? 'No timed build available' : '';
    if (!workspace.hidden) {
        for (const [url, card] of scene.cards) colour(card.el, nodes.get(url));
    }
}
metric.onchange = updateColours;

const typeEdges = byId('type-edges'), bodyEdges = byId('body-edges');
const provenance = ['Import', 'Type', 'Body', 'Both'];
function included(flags) {
    return !flags || (flags & 1 && typeEdges.checked) || (flags & 2 && bodyEdges.checked);
}

// Store only open pages. A page filter is local; the provenance mask is
// global and also applies to shortest paths and reverse edges.
const pages = new Map();
const pageSize = 8;
function pageKey(url, side) { return side + ':' + url; }
function sideName(side) {
    if (nodes === moduleNodes) return side === 'users' ? 'Imported by' : 'Imports';
    return side === 'users' ? 'Used by' : 'Uses';
}
function filtered(url, side, query = '') {
    const q = query.toLowerCase().trim();
    return [...neighbours(url, side)].filter(([other, flags]) => {
        if (!included(flags)) return false;
        if (!q) return true;
        const node = nodes.get(other);
        return (node.qualified || node.name).toLowerCase().includes(q);
    });
}
function children(url, side) {
    const page = pages.get(pageKey(url, side));
    if (!page) return [];
    return filtered(url, side, page.query).slice(page.start, page.start + page.size);
}
function openPage(url, side, query = '') {
    const page = {start: 0, size: pageSize, query};
    pages.set(pageKey(url, side), page);
    return page;
}
function toggle(url, side) {
    if (!pages.delete(pageKey(url, side))) openPage(url, side);
    draw();
    showNeighbours();
}

function makeCard(url) {
    const node = nodes.get(url);
    const card = element('div');
    card.className = 'card';
    card.dataset.node = url;
    card.dataset.kind = node.kind || 'module';
    if (url === root) card.id = 'current';
    const name = element('button');
    name.className = 'name';
    name.title = node.qualified || node.name;
    name.ariaLabel = 'Inspect ' + name.title;
    const parts = url.split('.html')[0].split('.');
    const label = node.kind ? node.name : parts.pop();
    name.append(element('strong', label), element('small', parts.join('.')));
    name.onclick = () => inspect(url);
    name.onkeydown = event => {
        if (event.key === 'Enter' && event.shiftKey) {
            event.preventDefault();
            location.hash = graphLink(url);
        }
    };
    name.ondblclick = () => { location.hash = graphLink(url); };
    const counts = element('div');
    for (const side of ['users', 'deps']) {
        const count = nodes === moduleNodes || (typeEdges.checked && bodyEdges.checked)
            ? node[side].length : filtered(url, side).length;
        const open = pages.has(pageKey(url, side));
        const button = element('button', `${open && count ? '−' : '+'} ${count}`);
        button.title = `${sideName(side)}: ${count} · ${name.title}`;
        button.ariaLabel = button.title;
        button.ariaExpanded = String(open && !!count);
        button.disabled = !count;
        button.dataset.side = side;
        button.onclick = () => {
            toggle(url, side);
            scene.cards.get(url).el.querySelector(`[data-side=${side}]`).focus({preventScroll: true});
        };
        if (side === 'deps') counts.append(element('small'));
        counts.append(button);
    }
    card.append(name, counts);
    colour(card, node);
    return card;
}

function drawEdges(width, height) {
    const svg = tag => document.createElementNS('http://www.w3.org/2000/svg', tag);
    const wires = svg('svg');
    wires.setAttribute('viewBox', `${-width} ${-height} ${2 * width} ${2 * height}`);
    wires.setAttribute('aria-hidden', 'true');
    for (const kind of provenance) {
        const marker = svg('marker');
        marker.id = 'arrow-' + kind;
        marker.dataset.edge = kind;
        marker.setAttribute('orient', 'auto');
        marker.setAttribute('markerWidth', 6);
        marker.setAttribute('markerHeight', 6);
        marker.setAttribute('refX', 6);
        marker.setAttribute('refY', 3);
        const tip = svg('path');
        tip.setAttribute('d', 'M0 0 L6 3 L0 6 Z');
        marker.append(tip);
        wires.append(marker);
    }
    for (const edge of scene.edges) {
        const {from, to, flags} = edge;
        const path = edge.el = svg('path');
        path.dataset.edge = provenance[flags];
        path.setAttribute('marker-end', `url(#arrow-${provenance[flags]})`);
        path.setAttribute('d', connector(scene.cards.get(from), scene.cards.get(to), scene.height, edge.reciprocal));
        const title = svg('title');
        title.textContent = `${nodes.get(from).name} → ${nodes.get(to).name} · ${provenance[flags]}`;
        path.append(title);
        wires.append(path);
    }
    return wires;
}

const selectedPath = new Set();
function highlight() {
    for (const [url, card] of scene.cards) {
        card.el.classList.toggle('selected', url === selected);
        card.el.classList.toggle('on-path', selectedPath.has(url));
    }
    const connections = byId('connections');
    connections.replaceChildren(element('summary', 'Visible connections'));
    for (const {from, to, el, flags} of scene.edges) {
        const connected = from === selected || to === selected;
        el.classList.toggle('connected', connected);
        if (!connected) continue;
        el.parentNode.append(el);
        const row = element('div');
        row.append(link(nodes.get(from).name, graphLink(from)), ' → ',
            link(nodes.get(to).name, graphLink(to)), ` · ${provenance[flags]}`);
        connections.append(row);
    }
    connections.hidden = connections.childElementCount === 1;
}

function centre() {
    canvas.scrollLeft = (diagram.scrollWidth - canvas.clientWidth) / 2;
    canvas.scrollTop = (diagram.scrollHeight - canvas.clientHeight) / 2;
}

function draw(reset = false) {
    // Symmetric room to pan around the origin. Preserve the focus's screen
    // position when adding/removing columns or changing the active page.
    const dx = canvas.scrollLeft - diagram.offsetWidth / 2;
    const dy = canvas.scrollTop - diagram.offsetHeight / 2;
    scene = neighbourhood(root, children);
    if (!scene.cards.has(selected)) inspect(root, false);
    const width = scene.width + columnStep, height = scene.height + rowStep;
    const em = n => n / 16 + 'em';
    diagram.style.fontSize = zoom.value + '%';
    diagram.style.width = `calc(100% + ${em(2 * width)})`;
    diagram.style.height = `calc(100% + max(50vh, ${em(2 * height)}))`;
    const layer = element('div');
    layer.style.width = em(2 * width);
    layer.style.height = em(2 * height);
    layer.append(drawEdges(width, height));
    for (const [url, card] of scene.cards) {
        const el = card.el = makeCard(url);
        el.style.left = em(width + card.x - cardWidth / 2);
        el.style.top = em(height + card.y - cardHeight / 2);
        el.style.width = em(cardWidth);
        el.style.height = em(cardHeight);
        layer.append(el);
    }
    diagram.replaceChildren(layer);
    highlight();
    byId('summary').textContent = scene.limited ? '120-node limit · collapse a branch or refocus' :
        `${nodes.get(root).name} · ${scene.cards.size} nodes · ${scene.edges.length} arrows`;
    if (reset) centre();
    else canvas.scrollTo(diagram.offsetWidth / 2 + dx, diagram.offsetHeight / 2 + dy);
}

// Only the inspected node gets paging and search controls. Never create a
// DOM list of all the users of a foundational declaration such as paths.
function showNeighbours() {
    const container = byId('neighbours');
    container.replaceChildren();
    const url = selected;
    for (const side of ['users', 'deps']) {
        const total = nodes.get(url)[side].length;
        const active = filtered(url, side);
        const title = sideName(side);
        const section = element('section');
        const heading = element('strong', `${title} · ${active.length}`);
        if (active.length !== total) heading.append(` of ${total}`);
        section.append(heading);
        container.append(section);
        if (!active.length) continue;
        if (nodes === declarationNodes) {
            const modules = new Set(active.map(([u]) => u.split('.html')[0]));
            section.append(` in ${modules.size} module${modules.size === 1 ? '' : 's'}`);
        }
        const key = pageKey(url, side);
        let page = pages.get(key);
        const search = element('input');
        search.type = 'search';
        search.placeholder = 'Filter by module or name';
        search.ariaLabel = `${title}: filter by module or name`;
        search.value = page?.query || '';
        const label = element('div');
        const jump = element('input');
        jump.type = 'number';
        jump.min = 1;
        jump.ariaLabel = `${title}: page`;
        const controls = element('div');
        const expand = element('button');
        expand.onclick = () => toggle(url, side);
        const previous = element('button', 'Previous');
        const next = element('button', 'Next');
        const all = element('button', 'Show all');
        controls.append(expand, previous, jump, next, all);
        if (active.length > pageSize || search.value) section.append(search);
        section.append(label, controls);
        function update() {
            const matches = search.value ? filtered(url, side, search.value) : active;
            const n = matches.length;
            const start = page?.start || 0;
            const end = Math.min(start + (page?.size || 0), n);
            const range = page && n ? `${start + 1}–${end} of ${n}` : page ? 'No matches' : 'Collapsed';
            label.textContent = range + (search.value ? ' · filtered' : '');
            previous.hidden = next.hidden = jump.hidden = !page || n <= page.size;
            if (!jump.hidden) {
                jump.max = Math.ceil(n / page.size);
                jump.value = start / page.size + 1;
                jump.title = `Page ${jump.value} of ${jump.max}`;
            }
            previous.disabled = !start;
            next.disabled = end === n;
            all.hidden = n > 40 || n <= (page?.size || pageSize);
            expand.textContent = page ? 'Collapse' : 'Expand';
        }
        search.oninput = () => { page = openPage(url, side, search.value); update(); draw(); };
        jump.onchange = () => {
            if (jump.value && jump.checkValidity()) page.start = (jump.value - 1) * page.size;
            update();
            draw();
        };
        previous.onclick = () => { page.start -= page.size; update(); draw(); };
        next.onclick = () => { page.start += page.size; update(); draw(); };
        all.onclick = () => { page = openPage(url, side, search.value); page.size = 40; update(); draw(); };
        update();
    }
}

const inspectorToggle = byId('inspect-toggle');
function showInspector(open) {
    inspector.hidden = !open;
    inspectorToggle.ariaExpanded = String(open);
}
inspectorToggle.onclick = () => showInspector(inspector.hidden);

async function inspect(url, open = true) {
    selected = url;
    if (open && inspector.hidden) {
        const {clientWidth, clientHeight} = canvas;
        showInspector(true);
        canvas.scrollBy((canvas.clientWidth - clientWidth) / 2, (canvas.clientHeight - clientHeight) / 2);
    }
    const node = nodes.get(url);
    const [page, anchor] = url.split('#');
    const panel = byId('selection');
    const preview = element('div');
    panel.replaceChildren(element('small', url === root ? 'FOCUS' : 'INSPECTING'), element('h2', node.name));
    if (anchor) panel.append(link(page.slice(0, -5), graphLink(page)), element('div', node.kind));
    if (url !== root) panel.append(link('Focus here', graphLink(url)), ' · ');
    panel.append(link('Open source ↗', url), preview);
    showNeighbours();
    inspector.scrollTop = 0;
    followSource();
    if (open) highlight();
    if (!anchor || location.protocol === 'file:') return;
    // Use the same catalog as reader hover previews. Each selection owns its
    // preview container, so a late fetch cannot overwrite a newer selection.
    const path = page.replace(/\.html$/, '.previews.json');
    const data = await fetch(path).then(r => r.ok ? r.json() : null).catch(() => null);
    const entry = data?.[anchor];
    if (entry?.signature) preview.append(element('pre', entry.signature));
    if (entry?.doc) preview.append(element('p', entry.doc));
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
        for (const [dep, flags] of neighbours(url, 'deps')) {
            if (!included(flags) || parent.has(dep)) continue;
            parent.set(dep, url);
            queue.push(dep);
        }
    }
}

destination.oninput = () => {
    selectedPath.clear();
    highlight();
    const targets = byId('targets');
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
    const to = matches[0][0];
    const path = shortestPath(root, to) || shortestPath(to, root);
    selectedPath.clear();
    route.textContent = path ? 'Shortest path: ' : 'No directed path with these dependency filters.';
    for (const url of path || []) {
        selectedPath.add(url);
        if (url !== path[0]) route.append(' → ');
        route.append(link(nodes.get(url).name, graphLink(url)));
    }
    highlight();
};

// Optional same-origin source reader. Keep the top-level fragment as the
// single history entry and leave modified clicks and proof controls alone.
const sync = byId('sync');
const sourceView = byId('source-view');
sync.parentElement.hidden = location.protocol === 'file:';
function followSource() {
    sourceView.hidden = !sync.checked || workspace.hidden;
    if (!sourceView.hidden) sourceView.contentWindow.location.replace(selected);
}
function requestDeclarations() {
    if (byId('declarations')) return;
    const script = element('script');
    script.id = 'declarations';
    script.src = 'declarations.js' + explorerVersion;
    script.onerror = () => {
        script.remove();
        if (workspace.hidden) byId('graph-status').firstChild.textContent = 'Declaration graph unavailable. ';
        else byId('graph-status').textContent = 'Declaration links open in the source viewer only.';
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
        if (url.origin !== location.origin) {
            link.target = '_blank';
            return;
        }
        const page = url.pathname.split('/').pop();
        if (page === 'index.html') link.target = '_top';
        if (!page.endsWith('.html') || !Object.hasOwn(imports, page.slice(0, -5))) return;
        const hash = link.href ? decodeURIComponent(url.hash) : '#' + link.id;
        // Until membership is known, let the source viewer follow the link.
        if (hash && !declarationNodes?.has(page + hash)) return;
        event.preventDefault();
        if (page + hash === root) inspect(root);
        else location.hash = graphLink(page + hash);
    });
};

function navigate() {
    const deepLink = location.hash.startsWith('#graph=');
    graph.hidden = !deepLink && location.hash !== '#graph';
    byId(graph.hidden ? 'home-search' : 'graph-search').append(byId('lookup'));
    byId('search').value = '';
    byId('results').replaceChildren();
    if (graph.hidden) {
        if (location.hash === '#browse') byId('browse').scrollIntoView();
        return;
    }
    let url = homeModule;
    if (deepLink) {
        try { url = decodeURIComponent(location.hash.slice(7)); }
        catch { url = ''; }
    }
    const declaration = url.includes('#');
    const status = byId('graph-status');
    workspace.hidden = inspectorToggle.hidden = true;
    function fallback(message) {
        status.textContent = message + ' ';
        const page = url.split('#')[0];
        if (page.endsWith('.html') && Object.hasOwn(imports, page.slice(0, -5)))
            status.append(link('Open source ↗', url));
    }
    if (declaration && !declarationNodes) {
        fallback('Loading declaration dependencies…');
        requestDeclarations();
        return;
    }
    if (!declaration && core.checked && !moduleNodes.has(url)) {
        core.checked = false;
        loadModules();
    }
    nodes = declaration ? declarationNodes : moduleNodes;
    picker.value = declaration ? '' : url;
    if (!nodes.has(url)) {
        fallback('No dependency data for this selection.');
        return;
    }
    status.replaceChildren();
    const mode = declaration ? 'Kernel dependencies' : 'Module imports';
    if (metric.dataset.mode !== mode) metric.checked = false;
    metric.dataset.mode = mode;
    byId('mode').textContent = mode;
    trace.hidden = byId('provenance').hidden = !declaration;
    core.parentElement.hidden = declaration;
    byId('metric-name').textContent = declaration ? 'Assumptions' : 'Command time';
    selectedPath.clear();
    trace.reset();
    byId('targets').replaceChildren();
    route.replaceChildren();
    workspace.hidden = inspectorToggle.hidden = false;
    pages.clear();
    root = url;
    openPage(url, 'users');
    openPage(url, 'deps');
    inspect(url, false);
    // Start with three readable columns on a laptop. On phones allow
    // horizontal panning rather than shrinking the text to fit all three.
    if (!scene) {
        const scale = parseFloat(getComputedStyle(canvas).fontSize) / 16;
        zoom.value = Math.min(100, Math.max(70, 100 * canvas.clientWidth / (880 * scale)));
    }
    draw(true);
    updateColours();
    canvas.focus({preventScroll: true});
}

loadModules();
picker.onchange = () => { location.hash = graphLink(picker.value); };
core.onchange = () => {
    loadModules();
    if (!moduleNodes.has(root)) location.hash = graphLink(homeModule);
    else navigate();
};
typeEdges.onchange = bodyEdges.onchange = () => {
    for (const page of pages.values()) page.start = 0;
    selectedPath.clear();
    route.replaceChildren();
    draw();
    showNeighbours();
};
showInspector(!matchMedia('(max-width: 52rem)').matches);
// The initial scale and centre depend on the lazy stylesheet's dimensions.
function startExplorer() {
    window.addEventListener('hashchange', navigate);
    navigate();
}
const graphStyle = byId('graph-style');
if (graphStyle.sheet) startExplorer();
else graphStyle.onload = startExplorer;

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
zoom.oninput = () => draw(true);
byId('centre').onclick = centre;
