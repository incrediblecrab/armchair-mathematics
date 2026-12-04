```python
import numpy as np
from itertools import combinations, product
from math import comb, prod

E = list(combinations(range(5), 2))
D = np.array([[int(v in e) for v in range(5)] for e in E], dtype=np.int64)

def sweep(q, t):
    # A packed integer represents ten edge capacities, in lexicographic edge order.
    w = (5*q).bit_length()
    shifts = np.arange(10, dtype=np.int64)*w
    mask = (1 << w)-1
    prev = np.array([0], dtype=np.int64)
    layers = []
    for n in range(1, 5*q+1):
        keep = []
        removed_here = 0
        for i in range(10):
            # Extend by the largest edge index, so each table is generated once.
            end = prev.searchsorted(1 << (w*(i+1)))
            a = prev[:end] + (1 << (w*i))
            if n > q:
                # Any previously feasible subtable is contained in an immediate
                # predecessor. The predecessor deleting edge i is good already
                # (here "good" means it still avoids all earlier witnesses).
                for h in range(i):
                    idx = np.flatnonzero(((a >> (w*h)) & mask) != 0)
                    if len(idx) == 0:
                        continue
                    sub = a[idx] - (1 << (w*h))
                    p = prev.searchsorted(sub)
                    ok = np.zeros(len(idx), dtype=bool)
                    valid = p < len(prev)
                    ok[valid] = prev[p[valid]] == sub[valid]
                    take = np.ones(len(a), dtype=bool)
                    take[idx[~ok]] = False
                    a = a[take]
            if n % q == 0 and len(a):
                x = (a[:, None] >> shifts) & mask
                d = x @ D
                b = (-(1-t)*d - t*np.roll(d, 1, axis=1)) % q
                feasible = (n + b.sum(axis=1) == 5*q)
                removed_here += int(feasible.sum())
                a = a[~feasible]
            keep.append(a)
        prev = np.sort(np.concatenate(keep))
        if n % q == 0:
            layers.append((n//q, removed_here, len(prev)))
    print("q,t", q, t, "(j, first witness at full table, surviving tables):",
          layers, "final survivors:", prev[:5].tolist(), flush=True)

for q in (2, 4):
    for t in range(q):
        sweep(q, t)

q, t = 4, 2
c = (3,1,2,2,2,2,2,2,2,2)
tot = [0]*6
example = None
for x in product(*(range(v+1) for v in c)):
    n = sum(x)
    if n % q:
        continue
    d = [sum(a for a,e in zip(x,E) if i in e) for i in range(5)]
    b = tuple((-(1-t)*d[i]-t*d[i-1]) % q for i in range(5))
    if n + sum(b) == 5*q:
        tot[n//q] += prod(comb(a,h) for a,h in zip(c,x))*prod(comb(q-1,h) for h in b)
        if example is None:
            example = (x, d, b)
print("indexed check:", q, t, c, "counts by j:", tot, "witness:", example)
```
