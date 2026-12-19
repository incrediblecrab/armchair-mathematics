```python
from collections import Counter
from functools import reduce
from math import gcd

r = (0, 1, 3, 6)

def comps(k, n=4):
    if n == 1:
        yield (k,)
    else:
        for i in range(k + 1):
            for tail in comps(k - i, n - 1):
                yield (i,) + tail

def pencil(k):
    col = {b: i for i, b in enumerate(comps(k))}
    rows = []
    for s in (1, 2):
        for a in comps(k - s):
            row = []
            for j in range(4):
                b = list(a)
                b[j] += s
                row.append((col[tuple(b)], r[j] + 7*a[j]))
            rows.append(row)
    return rows

def rational_rank(rows, q):
    basis = {}
    for entries in rows:
        v = {i: 1 + q*h for i, h in entries}
        while v:
            c = min(v)
            if c not in basis:
                basis[c] = v
                break
            u = basis[c]
            g = gcd(u[c], v[c])
            a, b = u[c] // g, v[c] // g
            w = {i: a*x for i, x in v.items()}
            for i, x in u.items():
                w[i] = w.get(i, 0) - b*x
            v = {i: x for i, x in w.items() if x}
            if v:
                content = reduce(gcd, v.values())
                if abs(content) > 1:
                    v = {i: x // content for i, x in v.items()}
    return len(basis)

# Every h-minor has degree at most h. Vanishing at h+1 distinct
# integers proves it is identically zero, simultaneously for all h-minors.
for k, h in [(5, 54), (6, 84)]:
    rows = pencil(k)
    ranks = {q: rational_rank(rows, q) for q in range(1, h + 2)}
    print("K:", k, "q range:", (1, h+1), "exact rank counts:", dict(Counter(ranks.values())))
    print("All order-%d minors vanish identically:" % h, max(ranks.values()) < h)
    if max(ranks.values()) >= h:
        print("Witness q:", next(q for q, rank in ranks.items() if rank >= h))
```
