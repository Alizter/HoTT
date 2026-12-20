
// CI timings are independent of fcc. Match both the source and command ranges.
async function commandTimes() {
    const page = location.pathname.split('/').pop().replace(/\.html$/, '');
    const response = await fetch(`timings/${page}.json`);
    if (!response.ok) return;
    const {source, times} = await response.json();
    if (source === document.querySelector('meta[name="hott-source"]').content) return times;
}

function setupTimings(button, openCatalog) {
    const elapsed = s => s < 1 ? `${Math.round(s * 1000)} ms` : `${s.toFixed(3)} s`;
    const bytes = n => n < 1024 ? `${n} B` : n < 1048576 ? `${(n / 1024).toFixed(1)} KiB` : `${(n / 1048576).toFixed(1)} MiB`;
    let rows, metric = 'time', overlay = true;
    button.onclick = async () => {
        const list = openCatalog('Command hotspots');
        if (!rows) {
            const times = await commandTimes().catch(() => null);
            rows = Array.from(document.querySelectorAll('[data-range]'), span => {
                const sample = times?.[span.dataset.range];
                // Older timing artifacts have only elapsed seconds.
                const [time, user, system] = Array.isArray(sample) ? sample : [sample];
                const allocated = span.hasAttribute('data-allocated') ? Number(span.dataset.allocated) : undefined;
                return {span, time, user, system, allocated};
            });
            if (!rows.some(row => row.time !== undefined)) metric = 'allocated';
        }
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
        check.checked = overlay;
        function render() {
            metric = select.value;
            const format = metric === 'allocated' ? bytes : elapsed;
            const ranked = rows.filter(row => row[metric] !== undefined).sort((a, b) => b[metric] - a[metric]);
            const sum = ranked.reduce((total, row) => total + row[metric], 0);
            const note = metric === 'allocated' ? 'fcc major-heap allocations (not peak or retained memory)' : `CI ${select.selectedOptions[0].textContent}`;
            list.querySelector('p').textContent = ranked.length
                ? `${note}: ${format(sum)} across ${ranked.length} commands. Showing the top 20 nonzero values.`
                : `No matching ${note} available.`;
            const max = ranked[0]?.[metric] || 1;
            for (const row of rows) {
                const value = row[metric];
                if (value === undefined) delete row.span.dataset.timing;
                else {
                    row.span.dataset.timing = format(value);
                    row.span.style.setProperty('--heat', .55 * Math.sqrt(value / max));
                }
            }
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
            overlay = check.checked;
            document.body.classList.toggle('show-timings', overlay);
        };
        render();
        check.onchange();
    };
}
