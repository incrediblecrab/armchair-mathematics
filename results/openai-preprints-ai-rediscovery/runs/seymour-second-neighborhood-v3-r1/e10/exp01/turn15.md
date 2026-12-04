```python
from collections import Counter
from itertools import combinations, product
from math import gcd
import numpy as np

# For independent coset orbits, a row threshold gives a loopless digraph
# on the orbit labels. A path through a reciprocal pair reaches its source
# orbit, so count that label in the reached set, even on the diagonal.
pairs = list(combinations(range(4), 2))
unit = np.array([y for y in product(range(2), repeat=4) if any(y)], dtype=np.int64)
dual = np.array([y for y in product(range(7), repeat=4) if gcd(*y) == 1],
                dtype=np.int64)
primal = np.array([x for x in product(range(1, 10), repeat=4) if gcd(*x) == 1],
                  dtype=np.int64)
counts, examples = {}, {}
strict_masks = set()
for c in product(range(4), repeat=6):
    f = [0]*4
    deg = [0]*4
    mask = 0
    for t, ((i,j), v) in enumerate(zip(pairs, c)):
        if v & 1: f[i] |= 1 << j
        if v & 2: f[j] |= 1 << i
        if v == 3:
            deg[i] += 1
            deg[j] += 1
            mask |= 1 << t
    reach = f.copy()
    for i,k in product(range(4), repeat=2):
        if (f[i] >> k) & 1:
            reach[i] |= f[k]
    q = np.array([[2*((f[i] >> j) & 1) - ((reach[i] >> j) & 1)
                   for j in range(4)] for i in range(4)], dtype=np.int64)
    key = tuple(sorted(deg, reverse=True))
    counts.setdefault(key, Counter())
    if ((unit @ q <= 0).all(axis=1)).any():
        counts[key]['binary dual'] += 1
        continue
    yd = np.flatnonzero((dual @ q <= 0).all(axis=1))
    if len(yd):
        counts[key]['other dual'] += 1
        continue
    xp = np.flatnonzero((primal @ q.T > 0).all(axis=1))
    assert len(xp), (c, q)
    counts[key]['strict'] += 1
    strict_masks.add(mask)
    examples.setdefault(key, (c, f, primal[xp[0]].tolist()))
for key, cnt in sorted(counts.items()):
    print(key, dict(cnt), 'strict example (code, rows, x):', examples.get(key))
mins = sorted(m for m in strict_masks if not any(n != m and m & n == n for n in strict_masks))
print('Minimal reciprocal edge sets permitting strict threshold rows:')
for m in mins:
    print([p for t,p in enumerate(pairs) if m >> t & 1])
assert sum(sum(c.values()) for c in counts.values()) == 4096
```
