```python
from itertools import permutations
from fractions import Fraction
from math import comb
import numpy as np

I = tuple(range(5))
edges = ([(i, (i+1) % 5) for i in I]
         + [(5+i, 5+(i+1) % 5) for i in I]
         + [(i, 5+i) for i in I])
N = 1 << len(edges)

def inv(p):
    return tuple(p.index(i) for i in I)

dihedral = [tuple((a+s*i) % 5 for i in I) for a in I for s in (1, -1)]

def orbit(p):
    return {tuple(d[q[i]] for i in inv(d))
            for d in dihedral for q in (p, inv(p))}

orbits = {p: len(orbit(p)) for p in permutations(I) if p == min(orbit(p))}
assert sum(orbits.values()) == 120

def graphic_ranks(n, edge_list):
    comp = np.empty((N, n), dtype=np.int8)
    comp[0] = np.arange(n)
    rank = np.zeros(N, dtype=np.int8)
    for i, (a, b) in enumerate(edge_list):
        h = 1 << i
        old = comp[:h]
        ca, cb = old[:, a:a+1], old[:, b:b+1]
        comp[h:2*h] = np.where(old == cb, ca, old)
        rank[h:2*h] = rank[:h] + (ca[:, 0] != cb[:, 0])
    return rank

def flat_mask(rank):
    flat = np.ones(N, dtype=bool)
    for i in range(15):
        h = 1 << i
        v = rank.reshape(-1, 2, h)
        flat.reshape(-1, 2, h)[:, 0, :] &= v[:, 0, :] < v[:, 1, :]
    return flat

def subset_sums(a):
    for i in range(15):
        v = a.reshape(-1, 2, 1 << i, *a.shape[1:])
        v[:, 1] += v[:, 0]

def gamma(by):
    r = len(by)-1
    full = (1 << (r-1))-1
    f = [0]*(full+1)
    f[0] = 1
    def extend(mask, last, cumulative):
        for j in range(last+1, r):
            key = mask | (1 << (j-1))
            ids = by[j]
            v = np.ones(len(ids), dtype=np.int64) if cumulative is None else cumulative[ids]
            f[key] = int(v.sum())
            if j < r-1:
                a = np.zeros(N, dtype=np.int64)
                a[ids] = v
                subset_sums(a)
                extend(key, j, a)
    extend(0, 0, None)
    h = f.copy()
    for i in range(r-1):
        bit = 1 << i
        for s in range(full+1):
            if s & bit:
                h[s] -= h[s ^ bit]
    assert min(h) >= 0
    g = [0]*4
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[full ^ s]
    return tuple(g)

def chow_independent(by):
    # Propositions 4.6 and 4.7, without flag h-numbers or gamma conversion.
    r = len(by)-1
    aug = [np.zeros((len(ids), i+1), dtype=np.int64) for i, ids in enumerate(by)]
    aug[0][0, 0] = 1
    H = np.zeros(r+1, dtype=np.int64)
    for i, v in enumerate(aug):
        H[r-i:] += (-1)**(r-i)*v.sum(axis=0)
        if i == r:
            break
        a = np.zeros((N, i+1), dtype=np.int64)
        a[by[i]] = v
        subset_sums(a)
        for j in range(i+1, r+1):
            w = (-1)**(j-i+1)*a[by[j]]
            for shift in range(j-i+1):
                aug[j][:, shift:shift+i+1] += w
    assert H[-1] == 0
    return tuple(map(int, H[:-1]))

L = graphic_ranks(10, edges)
Lf = flat_mask(L)
assert L[-1] == 9
parity = np.array([(-1)**s.bit_count() for s in range(N)], dtype=np.int8)
four_rungs = [(31 ^ (1 << i)) << 10 for i in I]
rows = {3: [], 4: []}
print("Permutation orbits:", len(orbits), "covering", sum(orbits.values()), flush=True)

for p, mult in orbits.items():
    vertices = p + I  # u_i and v_{p(i)} have the same image
    Q = graphic_ranks(5, [(vertices[a], vertices[b]) for a, b in edges])
    Qf = flat_mask(Q)
    assert Q[-1] == 4 and np.all(~Qf | Lf)
    for k in (3, 4):
        rank = np.minimum(L, Q+k)
        r = int(rank[-1])
        assert r == 4+k
        flats = flat_mask(rank)
        assert np.array_equal(flats, Qf | (Lf & (L-Q < k)))
        if k == 3:
            j, cycle = 0, set()
            while j not in cycle:
                cycle.add(j)
                j = p[j]
            if p == I or len(cycle) == 5:
                assert np.all(rank[four_rungs] == (3 if p == I else 4))
        by = [np.flatnonzero(flats & (rank == i)) for i in range(r+1)]
        g = gamma(by)
        a, b, c, d = g
        assert a == (-1)**r * int(parity[rank == r].sum())
        H = chow_independent(by)
        expanded = [0]*r
        for j, gj in enumerate(g):
            for m in range(r-2*j):
                expanded[j+m] += gj * comb(r-1-2*j, m)
        assert tuple(expanded) == H
        D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
        R = Fraction(D, (a*d)**2) if a*d else None
        rows[k].append((p, mult, g, D, R, H, tuple(map(len, by))))
        if D <= 0 or min(g) <= 0:
            print("EXCEPTION", k, rows[k][-1], flush=True)

def scaled_eval(g, t):
    n, m = t.numerator, t.denominator
    return sum(v*n**j*m**(3-j) for j, v in enumerate(g))

cuts = sorted({Fraction(-a, b) for a in range(1, 65) for b in range(1, 65)},
              key=lambda t: (abs(t.numerator)+t.denominator, t))
for k, rs in rows.items():
    gs = [z[2] for z in rs]
    print("k", k, "distinct cubics", len(set(gs)), "coefficient ranges",
          [(min(q), max(q)) for q in zip(*gs)])
    print("positive discriminants", sum(z[3] > 0 for z in rs), "/", len(rs))
    eligible = [z for z in rs if z[4] is not None]
    if eligible:
        low, high = min(z[4] for z in eligible), max(z[4] for z in eligible)
        print("normalized discriminant min/max", low, high)
        for z in eligible:
            if z[4] == low:
                print("MIN p,mult,g,disc,R,H,flatCounts =", z)
        print("identity gamma, R =", rs[0][2], rs[0][4])
    positive = [t for t in cuts if all(scaled_eval(g, t) > 0 for g in gs)]
    negative = [t for t in cuts if all(scaled_eval(g, t) < 0 for g in gs)]
    pair = next(((p, q) for p in positive for q in negative if p < q), None)
    if pair:
        p, q = pair
        print("common cuts p,q =", p, q, "min denom(p)^3 G(p), max denom(q)^3 G(q) =",
              min(scaled_eval(g, p) for g in gs), max(scaled_eval(g, q) for g in gs))
```
