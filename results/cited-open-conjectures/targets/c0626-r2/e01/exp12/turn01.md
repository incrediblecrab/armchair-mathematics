```python
from itertools import product
from collections import Counter
import numpy as np

q = 9
V = list(product(range(2), repeat=3))  # 000,001,010,011,100,101,110,111

# Write each capacity as q*m_i+r_i. After removing the monochromatic
# q-chunks, there are at least sum(r_i)-4*(q-1) disjoint opposite pairs.
# If sum(m_i)=0 or 1, 2q such pairs give a 4q-zero. If sum(m_i)=2,
# q such pairs and the two chunks suffice. Four chunks also suffice.
# Thus every block missing 4q has exactly three chunks and |r|=4q-4.
# Its residual must have no positive zero of length divisible by q:
# otherwise complete that zero to 4q using chunks.
free = np.array(list(product(range(q), repeat=4)), dtype=np.int16).T
d, f, g, h = free  # multiplicities at 011,101,110,111

def solutions(t, totals):
    X, Y, Z = totals
    e = X-f-g-h
    c = Y-d-g-h
    b = Z-d-f-h
    a = t-b-c-d-e-f-g-h
    z = np.stack((a,b,c,d,e,f,g,h))
    return z[:, ((z >= 0) & (z < q)).all(axis=0)]

bad = np.zeros((q,)*8, dtype=np.bool_)
for t in range(q, 4*q-3, q):
    n = 0
    for lifts in product(range(0,t+1,q), repeat=3):
        z = solutions(t, lifts)
        bad[tuple(z)] = True
        n += z.shape[1]
    print("residual zero multiplicity vectors, length", t, ":", n)

# Upward closure is exactly the bounded-multiplicity existence test.
for k in range(8):
    np.logical_or.accumulate(bad, axis=k, out=bad)

coords = np.indices((q,)*7, dtype=np.int8, sparse=True)
s = sum(coords)
support = sum((x != 0).astype(np.int8) for x in coords)
hist = Counter()
examples = {}
total = 0
for i in range(q):
    layer = (s == 4*q-4-i)
    total += np.count_nonzero(layer)
    good = layer & ~bad[i]
    counts = np.bincount((support[good] + int(i != 0)), minlength=9)
    for k, n in enumerate(counts):
        if n:
            hist[k] += int(n)
            if k not in examples:
                ix = np.flatnonzero(good & (support + int(i != 0) == k))[0]
                examples[k] = (i,) + tuple(map(int, np.unravel_index(ix,s.shape)))
print("residual capacity vectors examined:", int(total))
print("zero-free residuals by support:", dict(sorted(hist.items())))
print("one residual per support:", dict(sorted(examples.items())))
```
