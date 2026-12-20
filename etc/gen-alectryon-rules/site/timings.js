
// Timings come from a separate CI job. Never colour a different revision or
// match a command approximately: both the file digest and byte range must agree.
window.addEventListener('DOMContentLoaded', () => {
    const banner = document.querySelector('.alectryon-banner');
    if (!banner) return;
    const button = document.createElement('button');
    button.type = 'button';
    button.textContent = 'Timings';
    button.setAttribute('aria-pressed', 'false');
    banner.append(' ', button);
    let ready = false;
    button.onclick = async () => {
        if (!ready) {
            button.disabled = true;
            const page = location.pathname.split('/').pop().replace(/\.html$/, '');
            try {
                const response = await fetch(`timings/${page}.json`);
                if (!response.ok) throw new Error();
                const {source, times} = await response.json();
                if (source !== document.querySelector('meta[name="hott-source"]').content) throw new Error();
                const max = Math.max(.001, ...Object.values(times));
                for (const span of document.querySelectorAll('[data-range]')) {
                    const seconds = times[span.dataset.range];
                    if (seconds === undefined) continue;
                    span.dataset.timing = `${seconds} s`;
                    span.style.setProperty('--heat', .55 * Math.sqrt(seconds / max));
                    ready = true;
                }
            } catch {
                // Local documentation can be built without the timing job.
            }
            if (!ready) {
                button.textContent = 'No matching timings';
                return;
            }
            button.disabled = false;
        }
        const visible = document.body.classList.toggle('show-timings');
        button.setAttribute('aria-pressed', String(visible));
    };
});
