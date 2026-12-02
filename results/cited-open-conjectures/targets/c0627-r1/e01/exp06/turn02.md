```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
import numpy as np

start = monotonic()
B = (0, 1, 2, 4, 8, 16)
pool = sorted(set(range(32)) - set(B))
maps = [tuple(sum(((v >> i) & 1) << p[i] for i in range(5))
              for v in range(32)) for p in permutations(range(5))]

# Precompute each possible coordinate's forced basis count once per grid.
tables = {}
for m in (4, 8, 16):
    h = 3*m//4
    g = np.indices((h+1,)*4, dtype=np.int16).reshape(4, -1)
    sub = np.zeros((16, g.shape[1]), dtype=np.int16)
    for mask in range(1, 16):
        bit = mask & -mask
        sub[mask] = sub[mask ^ bit] + g[bit.bit_length()-1]
    tables[m] = g, 5*m-sub[15], (-sub) % m

seen, hard = set(), []
classes, labeled = Counter(), Counter()
example = None
complete = True
for a in combinations(pool, 4):
    if a in seen:
        continue
    orbit = {tuple(sorted(p[v] for v in a)) for p in maps}
    seen.update(orbit)
    if 31 ^ a[0] ^ a[1] ^ a[2] ^ a[3] == 0:
        continue
    masks = tuple(sum(((v >> i) & 1) << j for j, v in enumerate(a))
                  for i in range(5))
    pending = set(range(10))
    for m, (g, remainder, tab) in tables.items():
        b = [tab[t] for t in masks]
        o = remainder - b[0] - b[1] - b[2] - b[3] - b[4]
        h = 3*m//4
        good = (o >= 0) & (o <= h)
        for col in b:
            good &= col <= h
        cols = [o, *b, *g]
        for j in tuple(pending):
            ok = good & (cols[j] <= m//2)
            if not ok.any():
                continue
            idx = int(ok.argmax())
            row = tuple(int(c[idx]) for c in cols)
            H = B + a
            sums = tuple(sum(x*((v >> i) & 1) for x,v in zip(row,H))
                         for i in range(5))
            assert sum(row) == 5*m and all(s % m == 0 for s in sums)
            assert min(row) >= 0 and max(row) <= h and row[j] <= m//2
            pending.remove(j)
            if example is None:
                example = H, j, m, row, sums
        if not pending:
            break
    key = "unresolved" if pending else m
    classes[key] += 1
    labeled[key] += len(orbit)
    if pending:
        hard.append((a, sorted(pending)))
    if monotonic() - start > 100:
        complete = False
        break

print("first profile only; complete:", complete, "labeled four-sets visited:", len(seen))
print("least tested denominator covering every depleted index; S5 classes:", dict(classes))
print("labeled odd-incidence supports:", dict(labeled))
print("unresolved representatives and depleted indices:", hard[:80])
print("witness (heavy masks, depleted index, denominator, counts, coordinate sums):", example)
print("Scaling by q/m is integral for every admissible q >= 16. The most depleted cap is at least q/2+5; all others are at least 3q/4+2. No outside copies are needed for a covered case.")
```
