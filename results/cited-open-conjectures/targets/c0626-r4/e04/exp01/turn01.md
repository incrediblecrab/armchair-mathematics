```python
from itertools import permutations, product
from collections import Counter
import numpy as np

def bits(j):
    return tuple((j >> k) & 1 for k in range(3))

def canonical(cols):
    return min(tuple(sorted(sum(((j >> p[k]) & 1) << k for k in range(3))
                            for j in cols)) for p in permutations(range(3)))

orbits = Counter()
for a in range(1, 8):
    for b in range(a + 1, 8):
        for c in range(b + 1, 8):
            if a ^ b ^ c:
                orbits[canonical((a, b, c))] += 1
assert sum(orbits.values()) == 28

def F(i, u):
    return (i + u.sum(axis=-1),
            2 - i + ((u - 1) % 16).sum(axis=-1))

def hit(i, x, y):
    return np.logical_or.reduce([b - a == 1 for b in F(i, x) for a in F(i, y)])

# For x=(i,4z), Mx=(i,4*((Bz+2ic) mod 4)).
# The short output row, and all entries of B above bit 1, are invisible.
Z = np.array(list(product(range(4), repeat=3)), dtype=np.int16)
H = np.array(list(product(range(2), repeat=9)), dtype=np.int16).reshape(512, 3, 3)
C = np.array([bits(j) for j in range(8)], dtype=np.int16)
print("columns (bit 0 = first long row); orbit size; surviving B mod 4 at i=0;"
      " surviving (B mod 4,c) at both i; histogram by #allowed c per B", flush=True)
total = 0
for cols, mult in sorted(orbits.items()):
    P = np.array([bits(j) for j in cols], dtype=np.int16).T
    B = P + 2 * H
    Y = (Z @ B.transpose(0, 2, 1)) % 4
    keep = ~hit(0, 4 * Z, 4 * Y).any(axis=1)
    Y = Y[keep]
    counts = np.zeros(len(Y), dtype=int)
    for c in C:
        counts += ~hit(1, 4 * Z, 4 * ((Y + 2 * c) % 4)).any(axis=1)
    n = int(counts.sum())
    total += mult * n
    print(cols, mult, len(Y), n, dict(sorted(Counter(counts.tolist()).items())), flush=True)
print("surviving (B mod 4,c), columns sorted before lifting:", total, "of", 28*512*8)
```
