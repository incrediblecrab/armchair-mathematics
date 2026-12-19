```python
from pathlib import Path
import sys
sys.path.insert(0, str(Path.cwd()))
from guard6_experiment import *

out = {}
for m in (4, 3):
    cnt, hist = Counter(), Counter()
    kept = []
    for g in roots(m):
        cnt['eligible_orbits'] += 1
        if path6(g):
            continue
        cnt['P6_free'] += 1
        pairs = covers(g)
        hist[len(pairs)] += 1
        if not pairs:
            cnt['no_certified_cover'] += 1
            kept.append(g)
            continue
        ok = domain(g)
        if cnt['P6_free'] <= 2:
            assert all(bool((ok >> s) & 1) == (not path6(extend(g, s)))
                       for s in range(1 << len(g)))
        if all(all(requirements(len(g), ok, p, q)) for p, q in pairs):
            cnt['separate_domains_nonempty_for_every_pair'] += 1
            kept.append(g)
        else:
            cnt['eliminated_even_before_joint_realization'] += 1
    out[m] = kept
    print((m, 6-m), dict(cnt), 'certified-cover histogram',
          sorted(hist.items()), flush=True)
Path('guard6_roots.json').write_text(json.dumps(out))
```
