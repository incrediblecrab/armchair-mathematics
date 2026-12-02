```python
import numpy as np
from collections import Counter

# Six ordered (plus, minus) pairs, followed by the singleton e1.
# plus = (u, v1, v2, v3, v4, v5); minus = u - plus.
u = np.ones(5, dtype=np.int16)
e = np.eye(5, dtype=np.int16)
p = [u] + [e[i] + e[(i+1) % 5] for i in range(5)]
G = np.array([g for a in p for g in (a, u-a)] + [e[0]])
t = 4
shape = (t,) * 13
good = np.zeros(shape, dtype=bool)
flat = good.ravel()
nw = 0
for start in range(0, 4**12, 65536):
    j = np.arange(start, start+65536, dtype=np.int64)
    x = ((j[:, None] >> (2*np.arange(11, -1, -1))) & 3).astype(np.int16)
    s = 20 - x.sum(axis=1)
    ok = (s >= 0) & (s <= 3)
    x, j, s = x[ok], j[ok], s[ok]
    ok = ((x @ G[:12] + s[:, None]*G[12]) % 4 == 0).all(axis=1)
    flat[4*j[ok]+s[ok]] = True
    nw += int(ok.sum())
for i in range(13):
    np.logical_or.accumulate(good, axis=i, out=good)
# Keep precisely the maximal witness-free cap vectors under coordinatewise <=.
maxbad = ~good
for i in range(13):
    lo = (slice(None),)*i + (slice(0, -1),)
    hi = (slice(None),)*i + (slice(1, None),)
    maxbad[lo] &= good[hi]
hist = Counter()
reps = {}
for offset in range(0, flat.size, 262144):
    z = offset + np.flatnonzero(maxbad.ravel()[offset:offset+262144])
    if not len(z):
        continue
    x = ((z[:, None] >> (2*np.arange(12, -1, -1))) & 3)
    for row in x[x.sum(axis=1) >= 28]:
        row = tuple(map(int, row))
        key = sum(row)
        hist[key] += 1
        pairs = list(zip(row[:12:2], row[1:12:2]))
        A = tuple(sorted(pairs[1::2]))
        B = tuple(sorted(pairs[0::2]))
        sig = (row[-1], A, B)
        reps.setdefault(key, set()).add(sig)
print("exponent-4 multiplicity witnesses:", nw)
print("all maximal bad grid points:", int(maxbad.sum()))
print("maximal bad grid points still relevant for some q=4D>=8:", sorted(hist.items()))
for k in sorted(reps, reverse=True):
    print("sum", k, "distinct sorted signatures", len(reps[k]), "examples", sorted(reps[k])[:4])
# floor(m_i/D) is tested without assuming it is positive.
# A coarse bad box can meet the target only if D*(sum(b)+13)-13 >= 40D-5.
```
