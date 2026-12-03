```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import prod
import numpy as np
import sympy as sp

I = np.eye(8, dtype=np.int64)
u = np.array([1]*4 + [-1]*4, dtype=np.int64)

# Matrices on 8-space are stored multiplied by 4; they fix the all-ones vector.
def refl(a):                       # a is twice a root
    return 4*I - np.outer(a, a)

def mul(a, b):
    z = a @ b
    assert not (z % 4).any()
    return z // 4

swap = np.array([1, 0, 2, 3, 4, 5, 6, 7])
cycle = np.roll(np.arange(8), -1)
gens = [4*I[:, swap], 4*I[:, cycle], refl(u)]

# Right multiplication by S8 permutes columns. Sorting them gives a
# canonical representative K and the unique p such that x = K[:, p].
def split(x):
    order = sorted(range(8), key=lambda j: tuple(x[:, j]), reverse=True)
    return np.ascontiguousarray(x[:, order]), np.argsort(order)

reps = [4*I]
index = {reps[0].tobytes(): 0}
for K in reps:
    for s in gens:
        L, _ = split(mul(s, K))
        key = L.tobytes()
        if key not in index:
            index[key] = len(reps)
            reps.append(L)
assert len(reps) == 72

P = np.array(list(permutations(range(8))), dtype=np.int16)
n = len(P)
N = len(reps)*n
place = 8**np.arange(7, -1, -1, dtype=np.int64)
codes = P @ place

def rank(p):
    z = p @ place
    k = np.searchsorted(codes, z)
    assert np.array_equal(codes[k], z)
    return k

# Conjugation maps on elements encoded as (right coset, permutation).
# For the half-root reflection R, P R P^-1 has only 35 possibilities.
masks = (1 << P[:, :4]).sum(axis=1)
masks = np.minimum(masks, 255-masks)
half = []
for m in np.unique(masks):
    a = np.array([1 if int(m) & (1 << j) else -1 for j in range(8)])
    half.append((np.flatnonzero(masks == m), refl(a)))
assert len(half) == 35

conj = [np.empty(N, dtype=np.int32) for _ in gens]
for k, K in enumerate(reps):
    for j, s in enumerate(gens):
        out = conj[j][k*n:(k+1)*n]
        L = mul(s, K)
        if j < 2:
            V, p = split(L)
            inv = np.argsort((swap, cycle)[j])
            out[:] = n*index[V.tobytes()] + rank(p[P[:, inv]])
        else:
            for ix, R in half:
                V, p = split(mul(L, R))
                out[ix] = n*index[V.tobytes()] + rank(p[P[ix]])

seen = np.zeros(N, dtype=bool)
classes = []
for a in range(N):
    if seen[a]:
        continue
    front = np.array([a], dtype=np.int32)
    seen[a] = True
    size = 0
    while front.size:
        size += front.size
        parts = []
        for f in conj:
            y = f[front]
            y = y[~seen[y]]
            seen[y] = True
            parts.append(y)
        front = np.concatenate(parts)
    assert N % size == 0
    classes.append((reps[a//n][:, P[a % n]], N//size))
assert N == 2903040 and len(classes) == 60
assert sum(Fraction(1, c) for _, c in classes) == 1
del conj, seen

roots = [2*(I[i]-I[j]) for i, j in combinations(range(8), 2)]
for J in combinations(range(1, 8), 3):
    a = -np.ones(8, dtype=np.int64)
    a[[0, *J]] = 1
    roots.append(a)
assert len(roots) == 63              # one root of each opposite pair

weights = np.array([sign*(4*(I[i]+I[j])-1)
                    for i, j in combinations(range(8), 2)
                    for sign in (1, -1)])
wi = {tuple(v): i for i, v in enumerate(weights)}
def weight_perm(M):
    z = weights @ M.T
    assert not (z % 4).any()
    return np.array([wi[tuple(v)] for v in z//4])

edges = [[(i, int(j)) for i, j in enumerate(weight_perm(refl(a))) if i < j]
         for a in roots]

@lru_cache(None)
def orbit_labels(key):
    active = np.unpackbits(np.frombuffer(key, dtype=np.uint8))[:63]
    parent = list(range(56))
    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i
    for r in np.flatnonzero(active):
        for i, j in edges[r]:
            parent[find(i)] = find(j)
    return np.array([find(i) for i in range(56)])

# Columns of B/2 are a coroot lattice basis. The six differences span
# the integral zero-sum vectors on the first seven coordinates, and
# the last coordinate of u/2 is -1/2.
B = np.column_stack([2*(I[i]-I[i+1]) for i in range(6)] + [u])
left = sp.Matrix(B[:7].tolist()).inv()
pair = np.array(roots) @ B
assert not (pair % 4).any()
pair //= 4

def integers(M):
    assert all(v.is_Integer for v in M)
    return np.array(M.tolist(), dtype=np.int64)

def torus(M):
    w = left * sp.Matrix((M @ B)[:7].tolist()) / 4
    assert np.array_equal(M @ B, 4*B @ integers(w))
    A = 2*w - sp.eye(7)
    d = abs(int(A.det()))
    # x/d ranges through A^-1 Z^7 / Z^7.
    X = np.zeros((1, 7), dtype=np.int64)
    for g in integers(d*A.inv()).T:
        g = g % d
        old = set(map(tuple, X))
        blocks = [X]
        h = g
        while tuple(h) not in old:
            blocks.append((X+h) % d)
            h = (h+g) % d
        X = np.vstack(blocks)
    assert len(X) == d and len(set(map(tuple, X))) == d
    assert not ((X @ integers(A).T) % d).any()
    return d, X

rows = Counter()
delta = Fraction()
raw_weyl = Fraction()
order129 = Fraction()
for M, c in classes:
    d, X = torus(M)
    p = weight_perm(M)
    missed = np.zeros(d, dtype=bool)
    if not np.any(p == np.arange(56)):
        raw_weyl += Fraction(1, c)
        flags = np.packbits((X @ pair.T) % d == 0, axis=1)
        patterns, inv = np.unique(flags, axis=0, return_inverse=True)
        for i, pattern in enumerate(patterns):
            labels = orbit_labels(pattern.tobytes())
            if not np.any(labels == labels[p]):
                missed[inv.ravel() == i] = True
    m = int(missed.sum())
    rows[c, d, m] += 1
    delta += Fraction(m, c*d)
    orders = d // np.gcd(d, np.gcd.reduce(X, axis=1))
    order129 += Fraction(int(np.count_nonzero(missed & (orders == 129))), c*d)

G = 2**63 * prod(2**e-1 for e in (2, 6, 8, 10, 12, 14, 18))
H = 2**63 * prod(2**e-1 for e in (2, 5, 6, 8, 9, 12))
assert G % H == 0 and H % 43 and (G*delta).denominator == 1
assert order129 >= Fraction(6, 129)
print("degree, group order, derangement count:", G//H, G, int(G*delta))
print("nonzero (W-centralizer, torus order, missed): multiplicity")
for row, count in sorted(rows.items(), key=lambda kv: (kv[0][1], kv[0][0])):
    if row[2]:
        print(row, count)
print("zero-contribution Weyl classes:", sum(v for (c,d,m),v in rows.items() if not m))
print("order-129 contribution:", order129)
print("individual-weight estimate:", raw_weyl, "overcount:", raw_weyl-delta)
print("exact delta:", delta, "difference from 89/325:", delta-Fraction(89,325))
```
