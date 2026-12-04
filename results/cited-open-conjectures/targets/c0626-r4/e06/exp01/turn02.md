```python
from itertools import combinations, product
from math import comb, prod
import numpy as np

def vectors(q, r):
    return np.array(list(product(range(q), repeat=r)), dtype=np.int16)

bits = vectors(2, 9).reshape(512, 3, 3)
offsets = vectors(2, 3)

def setup(q):
    Z = vectors(q, 3)
    h = 32 // q
    radix = np.array([q*q, q, 1], dtype=np.int16)
    p = Z.sum(axis=1)
    b = p + q * (Z == 0).sum(axis=1)
    # Exact indexed multiplicity in A, with v omitted or included.
    weights = [
        np.array([prod(comb(31, (h*int(t)-v) % 32) for t in z) for z in Z],
                 dtype=object)
        for v in (0, 1)
    ]
    high = ((Z @ bits.transpose(0, 2, 1)) & 1) * (q // 2)
    return Z, radix, p, b, weights, high

def images(B, q, data):
    Z, radix, _, _, _, high = data
    return (((Z @ B.T + high) % q) @ radix)

def indexed_counts(Y, i, data):
    _, _, p, b, (omit, use), _ = data
    # Start with all of M(A). Remove M(U), add V from A, with
    # sum(U)=x, sum(V)=Mx, and |V|=|U|+1. The M(A) positions
    # omitted from the resulting selection uniquely determine x.
    if i == 0:
        r, z = np.nonzero(p[Y] == b)
        removed, added = use, omit
    else:
        r, z = np.nonzero(b[Y] == p + 1)
        removed, added = omit, use
    result = np.zeros(len(Y), dtype=object)
    np.add.at(result, r, removed[z] * added[Y[r, z]])
    return result

stats = {}
def record(stage, counts, matrices, c=None):
    s = stats.setdefault(stage, [0, 0, None, None])
    s[0] += len(counts)
    pos = np.flatnonzero(counts > 0)
    s[1] += len(counts) - len(pos)
    if len(pos):
        j = pos[counts[pos].argmin()]
        if s[2] is None or counts[j] < s[2]:
            s[2] = int(counts[j])
            s[3] = (matrices[j].tolist(), c)
    return np.flatnonzero(counts == 0)

d4, d8 = setup(4), setup(8)
for cols in combinations(range(1, 8), 3):
    if cols[0] ^ cols[1] == cols[2]:
        continue
    P = np.array([[(v >> j) & 1 for v in cols] for j in range(3)],
                 dtype=np.int16)
    Bs = P + 2*bits
    keep4 = record("8z, i=0", indexed_counts(images(P, 4, d4), 0, d4), Bs)
    for B in Bs[keep4]:
        Cs = B + 4*bits
        Y = images(B, 8, d8)
        keep8 = record("4z, i=0", indexed_counts(Y, 0, d8), Cs)
        if len(keep8):
            for c in offsets:
                Yc = Y[keep8] ^ int((4*c) @ d8[1])
                record("4z, i=1", indexed_counts(Yc, 1, d8), Cs[keep8], c.tolist())

for stage, (tested, zeros, minimum, argmin) in stats.items():
    print(stage, "tested", tested, "zeros", zeros,
          "minimum positive indexed slice count", minimum,
          "attained at (matrix rows, offset)", argmin)
assert [(v[0], v[1]) for v in stats.values()] == [
    (14336, 120), (61440, 576), (4608, 0)]
print("Uniform lower bound for the full N_96:", min(v[2] for v in stats.values()))
```
