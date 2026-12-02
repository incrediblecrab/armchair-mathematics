```python
from itertools import combinations
from math import comb, prod
from fractions import Fraction
from random import Random
import numpy as np
import sympy as sp

N, U, R = 7, 127, 10
V = [tuple((i >> j) & 1 for j in range(3)) for i in range(1, 8)]
L = {3, 5, 6}
anchors = [tuple(2 + ((s >> i) & 1) for i in range(N)) for s in range(128)]
am = np.array(anchors, dtype=np.int64)
y = sp.Symbol("y")

def det(a, b, c):
    return sum(a[i] * (b[(i+1)%3]*c[(i+2)%3] - b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))

def compute(p):
    triples = []
    for I in combinations(range(N), 3):
        d = det(*(V[i] for i in I))
        if (d % p if p else d):
            triples.append(sum(1 << i for i in I))
    rk = [3 if any(f & t == t for t in triples) else min(2, f.bit_count())
          for f in range(128)]
    states = []
    rank = np.full(3**N, -1, dtype=int)
    for c in range(3**N):
        f = sum(1 << i for i in range(N) if c // 3**i % 3 == 2)
        s = sum(1 << i for i in range(N) if c // 3**i % 3 == 1)
        if all(rk[f | (1 << i)] > rk[f] for i in range(N) if s >> i & 1):
            rank[c] = (f | s).bit_count() + rk[f]
            states.append((f, s))
    layers = [np.flatnonzero(rank == k) for k in range(R+1)]
    assert len(layers[0]) == len(layers[R]) == 1
    print("characteristic", p, "independent direction triples", len(triples),
          "flat types by rank", [len(t) for t in layers],
          "actual flats at all-two", sum(2**s.bit_count() for f,s in states), flush=True)

    # H initially contains B. Descending rank updates solve K H = B.
    H = np.zeros((3**N, 128, R+1), dtype=np.int64)
    for k, idx in enumerate(layers):
        H[idx, :, R-k] = (-1)**(R-k)
    for k in range(R, 0, -1):
        idx = layers[k]
        Z = np.zeros_like(H)
        Z[idx] = H[idx]
        # Absolute bound for seven zeta steps, prefix sums, subtraction, and update.
        bound = 5**N * int(np.abs(Z[idx]).max())
        assert 2*(R+1)*bound + int(np.abs(H).max()) < 2**63
        for i in range(N):
            v = Z.reshape(-1, 3, 3**i, 128, R+1)
            v[:,0] += v[:,1] * am[None,None,:,i,None] + v[:,2]
            v[:,1] += v[:,2]
        for j in range(k):
            gap = k-j
            lo = layers[j]
            prefix = Z[lo].cumsum(axis=-1)
            w = prefix.copy()
            w[..., gap+1:] -= prefix[..., :-(gap+1)]
            H[lo] -= (-1)**gap * w

    G = []
    for a, m in enumerate(anchors):
        h = list(map(int, H[0,a]))
        # Independent constant-term check: signed sum over spanning subsets.
        mu = sum(prod((m[i]-1 if f >> i & 1 else -m[i]) for i in range(N))
                 for f in range(128) if rk[f] == 3)
        assert h[0] == mu
        g = []
        for j in range(5):
            g.append(h[j])
            for t in range(10-2*j):
                h[j+t] -= g[-1]*comb(9-2*j,t)
        assert not any(h)
        G.append(tuple(g))
    C = list(G)
    for i in range(N):
        for s in range(128):
            if s >> i & 1:
                C[s] = tuple(a-b for a,b in zip(C[s], C[s ^ (1 << i)]))
    print("all-two gamma", G[0], "all-three gamma", G[-1],
          "distinct shifted-monomial coefficient vectors", len(set(C)), flush=True)
    return C

def specialize(C, m):
    w = [1]*128
    for s in range(1,128):
        b = s & -s
        w[s] = w[s ^ b] * (m[b.bit_length()-1]-2)
    return tuple(sum(w[s]*C[s][j] for s in range(128)) for j in range(5))

def scaled(g, z):
    a,b = z.numerator,z.denominator
    return sum(g[j]*(-a)**j*b**(4-j) for j in range(5))

def certificate(Cs):
    rows = set(g for C in Cs for g in C)
    if min(g[0] for g in rows) < 0 or min(g[4] for g in rows) < 0:
        return None
    if any(min(C[0][0], C[0][4]) <= 0 for C in Cs):
        return None
    # Shortest ordered sequence of rational separators with signs -, +, -.
    best = [(0,())] + [None]*3
    grid = sorted({Fraction(a,b) for a in range(1,41) for b in range(1,161)})
    for z in grid:
        vals = [scaled(g,z) for g in rows]
        for j in (3,2,1):
            if best[j-1] is None:
                continue
            sg = (-1)**j
            if (min(vals) >= 0 if sg == 1 else max(vals) <= 0) and all(
                    sg*scaled(C[0],z) > 0 for C in Cs):
                cost, seq = best[j-1]
                cand = (cost+z.numerator+z.denominator, seq+(z,))
                if best[j] is None or cand < best[j]:
                    best[j] = cand
    return None if best[3] is None else best[3][1]

def margins(C, zs):
    vec = lambda g: (g[0], *[(-1)**j*scaled(g,z) for j,z in enumerate(zs,1)], g[4])
    vals = list(map(vec,C))
    return vals[0], tuple(map(min,zip(*vals))), tuple(sum(v==0 for v in col) for col in zip(*vals))

Cs = {p:compute(p) for p in (2,0)}
both = certificate(list(Cs.values()))
print("joint separators", both, flush=True)
for p,C in Cs.items():
    zs = both or certificate([C])
    if zs:
        print("characteristic", p, "z", tuple(map(str,zs)),
              "(constant terms, minima over 128 monomials, zero counts)", margins(C,zs), flush=True)
    else:
        import base64, json, zlib
        print("no common certificate for characteristic", p, "coefficient table",
              base64.b85encode(zlib.compress(json.dumps(C).encode())).decode(), flush=True)

line_heavy = (2,3,10**9,5,10**6,10**3,7)
outside_heavy = (10**9,10**6,2,10**3,3,5,101)
samples = {line_heavy, outside_heavy, tuple(range(2,9))}
for n in (3,10**6):
    for s in range(128):
        samples.add(tuple(n if s >> i & 1 else 2 for i in range(N)))
rng = Random(7303)
for _ in range(96):
    size = lambda: rng.choice((2,3,5,11,101,10**3,10**6,10**12))
    samples.add(tuple(size() for _ in range(N)))
for p,C in Cs.items():
    cache = {}
    failures = []
    for m in sorted(samples):
        g = specialize(C,m)
        if g not in cache:
            P = sp.Poly.from_list(list(reversed(g)), y, domain=sp.ZZ)
            # Square-free Sturm counts, preserving multiplicities in the total.
            facs = P.sqf_list()[1]
            roots = sum(e*int(q.count_roots(-sp.oo,0)) for q,e in facs)
            cache[g] = (P.degree(),roots,all(e==1 for q,e in facs))
        deg,roots,simple = cache[g]
        if roots != deg:
            failures.append((m,g,cache[g]))
        if m in (line_heavy,outside_heavy):
            print("asymmetric sample", p,m,g,cache[g], flush=True)
    print("Sturm characteristic", p, "size vectors",len(samples),"distinct gamma",len(cache),
          "distinct simple quartics with four negative roots",
          sum(v==(4,4,True) for v in cache.values()),"failures",failures[:3], flush=True)
```
