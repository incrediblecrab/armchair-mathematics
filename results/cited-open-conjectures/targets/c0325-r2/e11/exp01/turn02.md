```python
from pathlib import Path
import sys, json, time
from collections import Counter
from itertools import combinations

work = Path("/tmp/sixred-gatas274")
sys.path.insert(0, str(work))
import red

rows = [(tuple(map(tuple, r)), n) for r, n in json.loads((work/"rows.json").read_text())]
start = time.monotonic()
hist = Counter()
hits = []
near = None
best = -1
nanchors = nsets = 0

for idx, (rs, multiplicity) in enumerate(rows):
    ps = red.pts(rs)
    if len(ps) < 6:
        continue
    aa = red.anchors(rs, ps)
    nsets += 1
    nanchors += len(aa)
    aset = set(aa)
    for L in aa:
        for blue in red.fixed(rs, ps, L, bmin=6, unsafe=False):
            if L != min(aset.intersection(blue)):
                continue
            assert len(set(blue)) == len(blue) and 6 <= len(blue) <= 15
            assert all(red.allowed(m, rs) for m in blue)
            assert all(sum(red.dot(p, m) == 0 for m in blue) == 1 for p in ps)
            assert all(any(red.dot(p, m) == 0 for p in ps) for m in blue)
            unsafe = set()
            for u, v in combinations(blue, 2):
                t = red.cross(u, v)
                if t[2]:
                    carriers = [i for i, r in enumerate(rs) if red.dot(r, t) == 0]
                    assert len(carriers) == 1
                    unsafe.update(carriers)
            k = len(unsafe)
            hist[len(blue), k] += 1
            if k > best:
                best = k
                near = (idx, rs, blue, sorted(unsafe))
            if k == 6:
                hits.append((idx, blue))
    if idx % 500 == 499:
        print("through class", idx, "seconds", round(time.monotonic()-start, 1), flush=True)

(work/"fixed-hits.json").write_text(json.dumps(hits))
print("classes with >=6 crossings", nsets, "multiple-crossing anchors", nanchors)
print("completions by (blue size, unsafe red count), counting each blue set once per red representative:", sorted(hist.items()))
print("maximum unsafe red count", best, "first such example", near)
print("all-unsafe hits", len(hits), "first", hits[:2], "seconds", round(time.monotonic()-start, 1))
```
