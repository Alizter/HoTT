// Both graphs use page-relative URLs as node identities. A selection is a
// normal fragment URL, so Back and Forward retrace the exploration.
document.getElementById('explore').hidden = false;
const graph = document.getElementById('graph');
const canvas = document.getElementById('canvas');
const diagram = document.getElementById('diagram');
const picker = document.getElementById('picker');
const moduleNodes = new Map(Object.keys(imports).map(name => [name + '.html', {
    name, deps: imports[name].map(dep => dep + '.html'), users: []
}]));
let declarationNodes;

function reverseEdges(nodes) {
    for (const [url, node] of nodes) {
        for (const dep of node.deps) nodes.get(dep).users.push(url);
    }
}
reverseEdges(moduleNodes);

// Declaration data can be substantially larger than the import graph.
// Load it only when following a declaration's Dependencies link.
function loadDeclarations(rows) {
    declarationNodes = new Map(rows.map(([url, name, edges]) => [url, {
        name, deps: edges.map(i => rows[i][0]), users: []
    }]));
    reverseEdges(declarationNodes);
    navigate();
}

function showNeighbours(id, urls, nodes) {
    const list = document.getElementById(id);
    list.replaceChildren();
    for (const url of urls) {
        const a = document.createElement('a');
        a.href = '#graph=' + encodeURIComponent(url);
        a.textContent = nodes.get(url).name;
        a.title = url.split('.html')[0];
        list.append(a);
    }
}

function centre() {
    canvas.scrollLeft = (diagram.offsetWidth - canvas.clientWidth) / 2;
    canvas.scrollTop = (diagram.offsetHeight - canvas.clientHeight) / 2;
}

function navigate() {
    const deepLink = location.hash.startsWith('#graph=');
    if (!deepLink && location.hash !== '#graph') return;
    graph.hidden = false;
    graph.scrollIntoView();
    let url = picker.value || 'HoTT.Basics.PathGroupoids.html';
    if (deepLink) {
        try { url = decodeURIComponent(location.hash.slice(7)); }
        catch { return; }
    }
    const declaration = url.includes('#');
    const status = document.getElementById('graph-status');
    if (declaration && !declarationNodes) {
        status.textContent = 'Loading declaration dependencies…';
        if (!document.getElementById('declarations')) {
            const script = document.createElement('script');
            script.id = 'declarations';
            script.src = 'declarations.js';
            script.onerror = () => { status.textContent = 'Declaration graph unavailable.'; };
            document.head.append(script);
        }
        return;
    }
    const nodes = declaration ? declarationNodes : moduleNodes;
    const node = nodes.get(url);
    canvas.hidden = !node;
    if (!node) {
        status.textContent = 'No dependency data for this selection.';
        return;
    }
    picker.value = declaration ? '' : url;
    const current = document.getElementById('current');
    current.href = url;
    current.textContent = node.name + ' ↗';
    const [left, right] = declaration ? ['Used by', 'Uses'] : ['Imported by', 'Imports'];
    status.textContent = `${left}: ${node.users.length} · ${right}: ${node.deps.length}`;
    showNeighbours('users', node.users, nodes);
    showNeighbours('dependencies', node.deps, nodes);
    centre();
}

const placeholder = new Option('Switch to the imports of a module…', '');
placeholder.disabled = true;
picker.add(placeholder);
for (const [url, node] of moduleNodes) picker.add(new Option(node.name, url));
picker.value = 'HoTT.Basics.PathGroupoids.html';
picker.onchange = () => { location.hash = 'graph=' + encodeURIComponent(picker.value); };
window.addEventListener('hashchange', navigate);
navigate();

// Use native scrolling for wheels and touch, and allow dragging the canvas.
let drag;
canvas.onpointerdown = e => {
    if (e.pointerType !== 'mouse' || e.button !== 0 || e.target.closest('a')) return;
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
