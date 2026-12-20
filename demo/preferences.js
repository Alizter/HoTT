
// Keep the same reading settings across the index and module pages. The site
// remains usable if the browser disallows persistent storage.
window.addEventListener('DOMContentLoaded', () => {
    const root = document.documentElement;
    const banner = document.querySelector('.alectryon-banner, header, main');
    if (!banner) return;
    const settings = document.createElement('details');
    settings.className = 'reading-settings';
    settings.innerHTML = `<summary>Appearance</summary>
        <label>Theme <select name="theme"><option>System</option><option>Light</option><option>Dark</option></select></label>
        <label>Text size <input type="range" name="size" min="80" max="160" step="5" value="100"></label>`;
    if (document.querySelector('.alectryon-root')) {
        settings.insertAdjacentHTML('beforeend',
            '<label class="pane-width">Goal width <input type="range" name="width" min="25" max="70" value="44"></label>');
    }
    banner.prepend(settings);
    const scheme = matchMedia('(prefers-color-scheme: dark)');
    function apply(control) {
        if (control.name === 'theme') {
            root.classList.toggle('hott-dark', control.value === 'Dark' ||
                (control.value === 'System' && scheme.matches));
        } else {
            root.style.setProperty('--reading-' + control.name, control.value + '%');
        }
    }
    for (const control of settings.querySelectorAll('select,input')) {
        const key = 'hott.reading.' + control.name;
        try { control.value = localStorage.getItem(key) || control.value; } catch {}
        control.oninput = () => {
            apply(control);
            try { localStorage.setItem(key, control.value); } catch {}
        };
        apply(control);
    }
    scheme.addEventListener('change', () => apply(settings.querySelector('select')));
});
