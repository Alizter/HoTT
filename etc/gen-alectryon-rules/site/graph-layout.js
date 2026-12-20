// Local layout in units of 1/16 em. Rebuild reachability from expanded
// pages, not from the previous drawing: a collapsed branch can share nodes
// (and even edges) with a branch that is still open.
const cardWidth = 224, cardHeight = 74;
const columnStep = cardWidth + 90, rowStep = cardHeight + 18;

function neighbourhood(root, children) {
    const cards = new Map([[root, {level: 0}]]);
    const columns = new Map([[0, [root]]]);
    const edges = new Map();
    let limited = false;
    // Map iteration visits newly inserted cards in breadth-first order. First
    // discovery fixes the layer, so cycles never re-enqueue a node.
    for (const [url, {level}] of cards) {
        for (const side of ['users', 'deps']) {
            for (const [other, flags] of children(url, side)) {
                if (!cards.has(other)) {
                    if (cards.size >= 120) {
                        limited = true;
                        continue;
                    }
                    const next = level + (side === 'users' ? -1 : 1);
                    if (!columns.has(next)) columns.set(next, []);
                    columns.get(next).push(other);
                    cards.set(other, {level: next});
                }
                const [from, to] = side === 'users' ? [other, url] : [url, other];
                edges.set(from + '\n' + to, {from, to, flags});
            }
        }
    }
    let width = 0, height = 0;
    for (const [level, urls] of columns) {
        urls.forEach((url, i) => {
            const card = cards.get(url);
            card.x = level * columnStep;
            // Keep the origin for the focus, including when expanding back
            // towards its column from the opposite side.
            const row = level ? i - (urls.length - 1) / 2 : i % 2 ? -(i + 1) / 2 : i / 2;
            card.y = row * rowStep;
            width = Math.max(width, Math.abs(card.x));
            height = Math.max(height, Math.abs(card.y));
        });
    }
    for (const edge of edges.values()) {
        edge.reciprocal = edges.has(edge.to + '\n' + edge.from);
    }
    return {cards, edges: [...edges.values()], width, height, limited};
}

// Attach arrows at card boundaries. Adjacent columns use Bézier fans;
// sideways/cross-layer dependencies travel in the gutters, not through cards.
function connector(a, b, height, reciprocal) {
    const delta = b.level - a.level;
    if (!delta) {
        const side = a.y < b.y ? 1 : -1;
        const x = a.x + side * cardWidth / 2;
        const bend = x + side * Math.min(90, 34 + Math.abs(a.y - b.y) / 6);
        return `M${x} ${a.y} C${bend} ${a.y} ${bend} ${b.y} ${x} ${b.y}`;
    }
    const side = Math.sign(delta);
    const x = a.x + side * cardWidth / 2, end = b.x - side * cardWidth / 2;
    const spread = Math.atan((b.y - a.y) / rowStep) * 14;
    const offset = reciprocal ? side * 9 : 0;
    const y = a.y + spread + offset, target = b.y - spread + offset;
    if (Math.abs(delta) === 1) {
        const mid = (x + end) / 2;
        return `M${x} ${y} C${mid} ${y} ${mid} ${target} ${end} ${target}`;
    }
    const lane = (y + target < 0 ? -1 : 1) * (height + rowStep / 2 + 5);
    return `M${x} ${y} h${side * 32} V${lane} H${end - side * 32} V${target} H${end}`;
}
