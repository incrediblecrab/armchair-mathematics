```python
from collections import Counter
from itertools import combinations, product
from math import comb
import numpy as np

h, t = (1, 1, 1, 0), (1, 0, 0, 1)
heavy = [h, (-1, 1, 1, 0), (1, -1, 1, 0), (1, 1, -1, 0), t]
single = {tuple(-a for a in x) for x in (h, t)}
cap = {x for x in product((-1, 0, 1), repeat=4)
       if any(x) and (sum(a*a for a in x[:3]) - x[3]**2) % 3 == 0}
points = heavy + sorted(cap - set(heavy))
X = np.array(points, dtype=np.int64)
mult = [8]*5 + [1 if x in single else 2 for x in points[5:]]
assert len(cap) == len(set(points)) == 20 and sum(mult) == 68
assert not any(np.all((X[i] + X[j] + X[k]) % 3 == 0)
               for i, j, k in combinations(range(20), 3))
assert sum(m//3 for m in mult) == 10

# Enumerate indexed light subsets; 15 is a padding label with zero contribution.
labels = np.repeat(np.arange(15), mult[5:]).tolist()
sels, sizes = [], []
for j in range(4):
    for s in combinations(labels, j):
        sels.append(s + (15,)*(3-j))
        sizes.append(j)
sels, sizes = np.array(sels), np.array(sizes)
assert len(sels) == sum(comb(28, j) for j in range(4))

def inv9(M):
    B = np.column_stack((M, np.eye(5, dtype=np.int64))) % 9
    for i in range(5):
        p = next(p for p in range(i, 5) if B[p, i] % 3)
        B[[i, p]] = B[[p, i]]
        B[i] = B[i] * pow(int(B[i, i]), -1, 9) % 9
        factors = B[:, i].copy()
        factors[i] = 0
        B = (B - factors[:, None]*B[i]) % 9
    assert np.array_equal(B[:, :5], np.eye(5, dtype=np.int64))
    return B[:, 5:]

def full_N36(G):
    # For each indexed light subset, the augmented target fixes the five
    # heavy counts modulo 9, hence uniquely in [0,8], even on a prefix.
    assert 2**28 * comb(8, 4)**5 < 2**64
    D = np.zeros((37, 9, 9, 9, 9), dtype=np.uint64)
    D[0, 0, 0, 0, 0] = 1
    n = 0
    for g, m in zip(G, mult):
        for _ in range(m):
            n += 1
            top = min(n, 36)
            D[1:top+1] += np.roll(D[:top], tuple(map(int, g)), axis=(1, 2, 3, 4))
    assert sum(map(int, D[36].flat)) == comb(68, 36)
    return int(D[36, 0, 0, 0, 0])

a = ((X[:, 0] + X[:, 3])**2 % 3)[:, None]
b = ((X[:, 1] + X[:, 2] + X[:, 3])**2 % 3)[:, None]
choose8 = np.array([comb(8, i) for i in range(9)], dtype=np.int64)
classes, first9, first36 = Counter(), Counter(), Counter()
distinct, survivors, screen36 = set(), [], []
example = None

for u in product(range(3), repeat=4):
    for tail in product(range(3), repeat=2):
        v = (0, 0) + tail
        G = (X + 3*(a*np.array(u) + b*np.array(v))) % 9
        distinct.add(G.tobytes())
        A = np.column_stack((np.ones(20, dtype=np.int64), G))
        I = inv9(A[:5].T)
        C = np.zeros((16, 5), dtype=np.int64)
        C[:15] = (-A[5:] @ I.T) % 9
        assert np.all((C[:15] @ A[:5] + A[5:]) % 9 == 0)
        c = (C[sels[:, 0]] + C[sels[:, 1]] + C[sels[:, 2]]) % 9
        lengths = sizes + c.sum(axis=1)
        ix9, ix36 = (np.flatnonzero(lengths == n) for n in (9, 36))
        has9, has36 = bool(ix9.size), bool(ix36.size)
        classes[has9, has36] += 1
        first9[int(sizes[ix9[0]]) if has9 else -1] += 1
        first36[int(sizes[ix36[0]]) if has36 else -1] += 1
        indexed36 = int(choose8[c[ix36]].prod(axis=1).sum())
        screen36.append((indexed36, u, v))
        if has36 and (example is None or indexed36 < example[0]):
            i = ix36[0]
            counts = np.r_[c[i], np.bincount(sels[i, :sizes[i]], minlength=15)]
            assert counts.sum() == 36 and np.all(counts <= mult)
            assert np.all((counts @ G) % 9 == 0)
            example = (indexed36, u, v,
                       [(x, int(n)) for x, n in zip(points, counts) if n],
                       (counts @ G).tolist())
        if not (has9 or has36):
            survivors.append((full_N36(G), u, v))

assert len(distinct) == sum(classes.values()) == 729
print("distinct lifts:", len(distinct), "indexed light selections per lift:", len(sels))
print("screen (has9, has36):", dict(sorted(classes.items())))
print("minimum light indices for 9 (-1=miss):", dict(sorted(first9.items())))
print("minimum light indices for 36 (-1=miss):", dict(sorted(first36.items())))
print("indexed 36 hits using <=3 lights, min/max:", min(screen36), max(screen36))
print("direct example (screen N36, u, v, residue:count pairs, integer sum):", example)
print("screen survivors:", len(survivors))
if survivors:
    print("full indexed N36 on survivors: min/max (N36,u,v):", min(survivors), max(survivors))
print("certified N36=0 parameters:", [(u, v) for n, u, v in survivors if n == 0])
```
