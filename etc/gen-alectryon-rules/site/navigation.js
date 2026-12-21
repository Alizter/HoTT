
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
