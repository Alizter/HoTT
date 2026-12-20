"""Export Rocq -time ranges from the separate CI timed build, not fcc."""

from hashlib import sha256
import json
from pathlib import Path
import re


def convert(report):
    source = report.with_suffix('').read_bytes()
    times = {}
    for line in report.read_text(encoding='utf-8', errors='replace').splitlines():
        match = re.match(r'^Chars (\d+) - (\d+) .*? ([\d.]+) secs\b(?:\s*\(([\d.]+)u,\s*([\d.]+)s\))?', line)
        if match:
            start, stop, real, user, system = match.groups()
            if 0 <= int(start) < int(stop) <= len(source):
                times[f'{start}:{stop}'] = [float(t) for t in (real, user, system) if t is not None]
    return {'source': sha256(source).hexdigest(), 'times': times}


if __name__ == '__main__':
    output = Path('alectryon-html/timings')
    output.mkdir(parents=True, exist_ok=True)
    totals = {}
    for root, prefix in [('theories', 'HoTT'), ('contrib', 'HoTT.Contrib')]:
        for report in Path(root).rglob('*.v.timing'):
            rel = report.relative_to(root).with_suffix('').with_suffix('')
            page = '.'.join([prefix, *rel.parts])
            data = convert(report)
            (output / (page + '.json')).write_text(json.dumps(data))
            if data['times']:
                totals[page] = [data['source'], sum(t[0] for t in data['times'].values())]
    (output / 'totals.json').write_text(json.dumps(totals))
