```python
from itertools import combinations, product
from collections import Counter
import numpy as np

n, d, h = 9, 3, 4
j = [np.arange(c) for c in (h, h, h + 1, h)]
x = np.concatenate((j[0], j[1], h + j[2], h + j[3]))
I = np.array(list(combinations(range(2*n - 1), n)), dtype=np.int16)
I = I[x[I].sum(axis=1) % n == 0]
doubles = np.array([n - len(set(row)) for row in x[I]])
counts, blocked_counts, min_doubles = [], [], Counter()
special = []
hardest = None
for u0, u1, t0, t1 in product(range(0, n, d), repeat=4):
    if any((u0 + t0*j[1]) % n == 0) or any((u1 + t1*j[3]) % n == 0):
        continue
    for b, s in product(range(n), repeat=2):
        y = np.concatenate((0*j[0], u0 + t0*j[1], b + s*j[2],
                            b + u1 + (s+t1)*j[3])) % n
        assert len(set(zip(x, y))) == 2*n-1
        hits = np.flatnonzero(y[I].sum(axis=1) % n == 0)
        count = len(hits)
        counts.append(count)
        blocked = ((h+1)*b + s*h*(h+1)//2) % d != 0
        if blocked:
            blocked_counts.append(count)
            md = int(doubles[hits].min()) if count else None
            min_doubles[md] += 1
        if (b, s) == (1, 0):
            special.append(((u0, u1, t0, t1), count, md))
        if hardest is None or count < hardest[0]:
            witness = [(int(x[i]), int(y[i])) for i in I[hits[0]]] if count else None
            hardest = (count, (u0, u1, t0, t1, b, s), witness)
print("squarefree tuples, count range:", len(counts), min(counts), max(counts))
print("one-per-column blocked by d, count range:", len(blocked_counts), min(blocked_counts), max(blocked_counts))
print("minimum doubled columns among witnesses, histogram for blocked tuples:", dict(min_doubles))
print("b=1,s=0: ((u0,u1,t0,t1), #zero subsets, min doubles):", special)
print("minimum-count example and explicit witness:", hardest)
```
