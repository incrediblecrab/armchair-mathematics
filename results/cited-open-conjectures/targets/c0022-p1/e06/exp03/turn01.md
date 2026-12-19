```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import numpy as np
import sympy as sp

def vectors(n):
    return ((np.arange(3**n)[:, None] // (3**np.arange(n))) % 3).astype(np.int16)

def rref(a):
    a = a.copy() % 3
    piv = []
    for j in range(a.shape[1]):
        r = len(piv)
        nz = np.flatnonzero(a[r:, j])
        if not len(nz):
            continue
        s = r + nz[0]
        a[[r, s]] = a[[s, r]]
        a[r] = a[r] * a[r, j] % 3
        f = a[:, j].copy()
        f[r] = 0
        a = (a - f[:, None] * a[r]) % 3
        piv.append(j)
    return a, piv

def kernel(a):
    b, piv = rref(a)
    free = [j for j in range(a.shape[1]) if j not in piv]
    z = np.zeros((len(free), a.shape[1]), dtype=np.int16)
    z[:, free] = np.eye(len(free), dtype=np.int16)
    z[:, piv] = -b[:len(piv), free].T % 3
    assert not np.any(z @ a.T % 3)
    return z

x = sp.symbols("x")
factors = sp.factor_list(sp.Poly(x**11 - 1, x, modulus=3))[1]
g = min(tuple(int(f.nth(j)) % 3 for j in range(6))
        for f, m in factors if f.degree() == 5)
# Take the primitive eleventh root to be X mod g.
G = np.zeros((6, 11), dtype=np.int16)
for j in range(6):
    G[j, j:j+6] = g
G, piv = rref(G)
assert piv == list(range(6))
H = kernel(G)
V2, V5, V6, V7 = map(vectors, (2, 5, 6, 7))
qw = np.count_nonzero(V6 @ G % 3, axis=1)
assert np.min(qw[1:]) == 5
print("g ascending:", g, "Q weights:", np.bincount(qw).tolist(), flush=True)

# The 729 cosets modulo Q-perp have unique representatives (s,0^5).
# Precompute the minimizers t in each coset, excluding the zero word.
base = V5 @ H % 3
w = (np.count_nonzero((V6[:, None, :] + base[None, :, :6]) % 3, axis=2)
     + np.count_nonzero(base[:, 6:], axis=1))
w[0, 0] = 12
mw = w.min(axis=1)
leaders = [np.flatnonzero(row == m) for row, m in zip(w, mw)]
pow6, pow7 = 3**np.arange(6), 3**np.arange(7)

def planes():
    for p, q in combinations(range(6), 2):
        slots = [(0,j) for j in range(p+1, 6) if j != q]
        slots += [(1,j) for j in range(q+1, 6)]
        a = np.zeros((2,6), dtype=np.int16)
        a[0,p] = a[1,q] = 1
        for vals in vectors(len(slots)):
            for ij, v in zip(slots, vals):
                a[ij] = v
            yield a

@lru_cache(None)
def translation(s):
    return (((V7 + V7[s]) % 3) @ pow7).astype(np.int16)

def shells(M):
    steps = np.concatenate((M.T, -M.T % 3)) @ pow7
    assert len(set(steps)) == 22 and 0 not in steps
    adj = np.column_stack([translation(int(s)) for s in steps])
    dist = np.full(len(V7), -1, dtype=np.int16)
    dist[0] = 0
    front = np.array([0])
    layers = []
    while len(front):
        layers.append(front)
        hit = np.zeros(len(V7), dtype=bool)
        hit[adj[front]] = True
        front = np.flatnonzero(hit & (dist < 0))
        dist[front] = len(layers)
    assert np.all(dist >= 0)
    return dist, adj, layers

stats, rejected, regular = Counter(), Counter(), Counter()
example = {}
total = 0
for P in planes():
    total += 1
    ids = ((V2 @ P) % 3) @ pow6
    m = int(mw[ids].min())
    coeff = []
    for h in np.flatnonzero(mw[ids] == m):
        ts = V5[leaders[ids[h]]]
        coeff.append(np.column_stack((ts, np.tile(V2[h], (len(ts), 1)))))
    Y = np.vstack(coeff)
    rank = len(rref(Y)[1])
    stats[m, len(Y), rank] += 1
    if rank != 7:
        continue
    M = np.vstack((H, np.pad(P, ((0,0), (0,5)))))
    assert np.all(np.count_nonzero(Y @ M % 3, axis=1) == m)
    dist, adj, layers = shells(M)
    d = len(layers) - 1
    triples = []
    for i, layer in enumerate(layers):
        delta = dist[adj[layer]] - i
        counts = np.column_stack([(delta == j).sum(axis=1) for j in (-1,0,1)])
        if np.any(counts != counts[0]):
            rejected[d, i] += 1
            key = ("nonuniform", d, i)
            if key not in example:
                j = np.flatnonzero(np.any(counts != counts[0], axis=1))[0]
                example[key] = (P.tolist(), V7[layer[[0,j]]].tolist(),
                                counts[[0,j]].tolist())
            break
        triples.append(tuple(map(int, counts[0])))
    else:
        N = []
        for layer in layers:
            n = np.count_nonzero(V7[layer] @ Y.T % 3 == 0, axis=1)
            assert np.all(n == n[0])
            N.append(int(n[0]))
        L = len(Y)
        assert Fraction(3*N[1]-L, 2*L) == Fraction(22-3*m, 22)
        scores = {i: Fraction(i*i*(L-N[1]), L-N[i]) for i in range(d//2+1, d+1)}
        winners = tuple(i for i, s in scores.items() if s == max(scores.values()))
        array = (tuple(t[2] for t in triples[:-1]), tuple(t[0] for t in triples[1:]))
        key = (array, m, L, tuple(N), winners)
        regular[key] += 1
        if key not in example:
            example[key] = {"C_generator": kernel(M).tolist(),
                            "scores": {i:str(s) for i,s in scores.items()},
                            "endpoint_beaten": not ({d-1,d} & set(winners))}
assert total == 11011
print("total:", total, "histogram (minimum dual weight, |Y|, ternary rank):",
      sorted(stats.items()))
print("rank-seven failures (diameter, first nonuniform shell):", sorted(rejected.items()))
print("regular signatures and counts:", list(regular.items()))
for key, value in example.items():
    print("representative:", key, value)
```
