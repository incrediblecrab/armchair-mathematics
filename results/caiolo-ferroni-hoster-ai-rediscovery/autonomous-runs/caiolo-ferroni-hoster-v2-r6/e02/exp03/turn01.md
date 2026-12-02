```python
from itertools import combinations
from math import comb, perm
import numpy as np
import sympy as sp

edges = [(i, j) for i in range(3) for j in range(3, 7)]
edges += list(combinations(range(3), 2)) + [(3, 4)]
n = len(edges)
N = 1 << n
top = N - 1
masks = np.arange(N, dtype=np.int32)
bits = [1 << e for e in range(n)]
x = sp.Symbol("x")

def subset_ranks(p, d5, d6):
    pts = [(i, i*i + (d5 if i == 5 else d6 if i == 6 else 0)) for i in range(7)]
    rows = np.zeros((1, n, 14), dtype=np.int32)
    for e, (i, j) in enumerate(edges):
        for k in range(2):
            v = (pts[i][k] - pts[j][k]) % p
            rows[0, e, 2*i+k] = v
            rows[0, e, 2*j+k] = -v % p
    inv = np.array([0] + [pow(a, -1, p) for a in range(1, p)], dtype=np.int32)
    rank = np.zeros(1, dtype=np.int8)
    for e in range(n):
        pivot, rest = rows[:, 0], rows[:, 1:]
        idx = np.arange(len(pivot))
        col = (pivot != 0).argmax(axis=1)
        lead = pivot[idx, col]
        rank = np.concatenate((rank, rank + (lead != 0)))
        if e + 1 < n:
            factor = rest[idx, :, col] * inv[lead, None] % p
            reduced = (rest - factor[:, :, None] * pivot[:, None, :]) % p
            rows = np.concatenate((rest, reduced), axis=0)
    return rank

def gamma(cl, flats, r):
    # A label sequence determines its chain, so base-2^40 digits never carry.
    assert perm(n, r) < 1 << 40
    state = [None] * N
    state[0] = ([0]*n + [1], [0]*n)  # initial label sentinel above all edges
    closure = cl.tolist()
    for f in flats.tolist():
        down, up = state[f]
        state[f] = None
        if f == top:
            assert not any(up)
            packed = sum(down)
            g = [(packed >> (40*k)) % (1 << 40) for k in range((r-1)//2 + 1)]
            assert packed >> (40*len(g)) == 0
            return g
        suffix, prefix = sum(down) + sum(up), 0
        for e, bit in enumerate(bits):
            suffix -= down[e] + up[e]
            if not f & bit:
                t = closure[f | bit]
                added = t ^ f
                if added & -added == bit:
                    if state[t] is None:
                        state[t] = ([0]*n, [0]*n)
                    state[t][0][e] += suffix
                    if t != top:
                        state[t][1][e] += prefix << 40
            prefix += down[e]

def incidence(levels):
    # D_st=(-x)^d, E_st=(-1)^d. The twisted kernel is D^{-1} E.
    # Hence A H*=D for A=(xD-E)/(x-1), with A_st=(-1)^d(1+...+x^d).
    r = len(levels)-1
    # At any fixed flat rank, upper chains extend injectively to full chains.
    # Theorem 4.9 bounds their total coefficient mass by 2^(r-1) per chain.
    assert (r+1)**2 * 2**(r-1) * perm(n, r) < 2**63
    h = np.zeros((N, r+1), dtype=np.int64)
    for j, fs in enumerate(levels):
        h[fs, r-j] = (-1)**(r-j)
    for k in range(r, 0, -1):
        fs = levels[k]
        width = max(1, r-k)
        assert not h[fs, width:].any()
        z = np.zeros((N, width), dtype=np.int64)
        z[fs] = h[fs, :width]
        for bit in bits:
            block = z.reshape(-1, 2, bit, width)
            block[:, 0] += block[:, 1]
        for j in range(k):
            lower = levels[j]
            term = z[lower] if (k-j) % 2 else -z[lower]
            out = h[lower]
            for a in range(k-j+1):
                out[:, a:a+width] += term
            h[lower] = out
    assert h[0, r] == 0
    return h[0, :r].tolist()

def sturm(P):
    Q = P.sqf_part().to_field()
    seq = Q.sturm()
    def variations(values):
        signs = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (Q.degree(),
            variations([(-1)**s.degree()*s.LC() for s in seq]),
            variations([s.eval(0) for s in seq]),
            variations([s.LC() for s in seq]))

triples = list(combinations(range(3, 7), 3))
restrictions = [sum(bits[e] for e, (i, j) in enumerate(edges) if i < 3 and j in T)
                for T in triples]
print("K33 rank tuple indexed by B-triples", triples, flush=True)
results = []
for p in (7, 11, 101):
    for d5, d6 in ((0, 0), (0, 1), (1, 1), (1, -1)):
        rank = subset_ranks(p, d5, d6)
        r = int(rank[top])
        assert r == 11
        cl = np.zeros(N, dtype=np.int32)
        for bit in bits:
            cl += bit * (rank[masks | bit] == rank)
        flats = masks[cl == masks]
        levels = [flats[rank[flats] == j] for j in range(r+1)]
        g = gamma(cl, flats, r)
        mu = sum((-1)**s.bit_count() for s in masks[rank == r].tolist())
        assert g[0] == (-1)**r * mu
        h = incidence(levels)
        assert h == [sum(c*comb(r-1-2*k, j-k) for k, c in enumerate(g)
                             if 0 <= j-k <= r-1-2*k) for j in range(r)]
        G = sp.Poly.from_list(g[::-1], x, domain=sp.ZZ)
        H = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ)
        sg, sh = sturm(G), sturm(H)
        print((p, d5, d6), "flats", len(flats), "K33", rank[restrictions].tolist(),
              "G ascending", g, "Sturm (sqf degree,V-,V0,V+) G,H", sg, sh, flush=True)
        if sh[1] - sh[2] != sh[0]:
            print("CANDIDATE H ascending", h, flush=True)
        results.append(G)

if all(sturm(G)[:3] == (5, 5, 0) for G in results):
    isol = [[ab for ab, mult in G.intervals(eps=sp.Rational(1, 10**8))]
            for G in results]
    separators = []
    for i in range(4):
        lo = max(a[i][1] for a in isol)
        hi = min(a[i+1][0] for a in isol)
        if lo >= hi:
            break
        for den in range(1, 100000):
            q = sp.Rational(sp.ceiling(hi*den)-1, den)
            if lo < q < hi:
                separators.append(q)
                break
    if len(separators) == 4:
        print("Common interior separators, left to right:", separators)
        for q in separators:
            vals = [int(G.eval(q)*sp.denom(q)**5) for G in results]
            print(q, "range of denominator-cleared evaluations:", min(vals), max(vals))
```
