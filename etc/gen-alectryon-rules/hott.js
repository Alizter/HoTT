
window.addEventListener('DOMContentLoaded', () => {
    const banner = document.querySelector('.alectryon-banner');
    if (banner) {
        const home = document.createElement('a');
        home.href = 'index.html';
        home.textContent = 'HoTT library';
        const graph = document.createElement('a');
        const page = decodeURIComponent(location.pathname.split('/').pop());
        graph.href = 'index.html#graph=' + encodeURIComponent(page);
        graph.textContent = 'Dependencies';
        banner.prepend(home, ' · ', graph, ' — ');
    }
    // Preserve normal Ctrl/Cmd-click on links inside clickable sentences.
    document.querySelector('.alectryon-io').addEventListener('click', event => {
        if ((event.ctrlKey || event.metaKey) && event.target.closest('a[href]'))
            event.stopPropagation();
    }, true);
    // Some browsers report any-hover: none even with a working mouse.
    // Use actual pointer input without turning a touch tap into sticky hover.
    const root = document.querySelector('.alectryon-root');
    root.addEventListener('pointerover', event => {
        root.classList.toggle('hott-mouse', event.pointerType === 'mouse');
    });
    const wide = matchMedia('screen and (min-width: 60rem)');
    const adapt = () => Alectryon.styles.setStyle(wide.matches ? 'windowed' : 'centered');
    adapt();
    wide.addEventListener('change', adapt);

    // Pin a single goal in the side panel without moving the source.
    document.addEventListener('change', event => {
        const toggle = event.target;
        if (!toggle.matches('.alectryon-windowed .alectryon-sentence > .alectryon-toggle')) return;
        const sentence = toggle.parentElement;
        toggle.checked = false;
        if (sentence.classList.contains('alectryon-target')) Alectryon.slideshow.end();
        else Alectryon.slideshow.navigate(sentence.alectryon_index, true);
    });
});
