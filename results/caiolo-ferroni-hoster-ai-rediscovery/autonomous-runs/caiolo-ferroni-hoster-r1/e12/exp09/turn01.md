```python
import math
from collections import Counter
from fractions import Fraction

import numpy as np
import sympy as sp

x = sp.Symbol("x")
v = range(7)
pc = np.array([a.bit_count() for a in range(128)], dtype=np.int16)
loops = np.arange(128)
occ = np.indices((3,) * 7, dtype=np.int16).reshape(7, -1)
support = sum((occ[i] > 0) * (1 << i) for i in v)
size0 = pc[:, None] + occ.sum(axis=0, dtype=np.int16)
delta0 = np.zeros_like(size0)

for mask in range(128):
    ix = np.flatnonzero(support == mask)
    unseen = set(v)
    while unseen:
        start = unseen.pop()
        stack, comp = [start], [start]
        while stack:
            a = stack.pop()
            for b, edge in [((a + 1) % 7, a), ((a - 1) % 7, (a - 1) % 7)]:
                if mask & (1 << edge) and b in unseen:
                    unseen.remove(b)
                    stack.append(b)
                    comp.append(b)
        cm = sum(1 << a for a in comp)
        edges = occ[np.ix_(comp, ix)].sum(axis=0, dtype=np.int16)
        delta0[:, ix] += np.maximum(0, pc[loops & cm, None] + edges - len(comp))

shape0 = (2,) * 7 + (3,) * 7
size0, delta0 = size0.reshape(shape0), delta0.reshape(shape0)

def orbit(mask):
    return {sum(((mask >> i) & 1) << ((d * i + a) % 7) for i in v)
            for d in (-1, 1) for a in v}

reps = sorted({min(orbit(b)) for b in range(128)}, reverse=True)
assert reps[0] == 127 and sum(len(orbit(b)) for b in reps) == 128

def variations(signs):
    a = [z for z in signs if z]
    return sum(s != t for s, t in zip(a, a[1:]))

def sturm_ends(p):
    seq = p.sturm()
    return (variations([int(sp.sign(q.LC())) * (-1)**q.degree() for q in seq]),
            variations([int(sp.sign(q.eval(0))) for q in seq]))

def solve(mask, k):
    es = tuple(2 + ((mask >> i) & 1) for i in v)
    cut = (slice(None),) * 7 + tuple(slice(d) for d in es)
    size, delta = size0[cut], delta0[cut]
    rank = np.ascontiguousarray(size - np.maximum(0, delta - k))
    r, n = int(rank.flat[-1]), int(size.flat[-1])
    assert r == 7 + k
    girth = int(size[rank < size].min())
    if girth >= r:
        return {"girth": girth, "paving": True}

    flat = np.ones(rank.shape, dtype=bool)
    for axis in range(14):
        f, a = np.moveaxis(flat, axis, 0), np.moveaxis(rank, axis, 0)
        f[:-1] &= a[:-1] < a[1:]
    ids = [np.flatnonzero(flat.ravel() & (rank.ravel() == j)) for j in range(r + 1)]
    assert ids[0].tolist() == [0] and ids[r].tolist() == [rank.size - 1]

    # A P = Z(-x)[:,top], A_st=(-1)^h(1+...+x^h).
    # Prop. 2.5 gives the high coefficients from the low half.
    s, m = r - 1, (r - 1) // 2
    P = np.zeros((rank.size, m + 1), dtype=np.int64)
    for j in range(r + 1):
        if r - j <= m:
            P[ids[j], r - j] = (-1)**(r - j)
    # Even as modular arithmetic, int64 recovers the coefficients uniquely:
    # each maximal chain has a distinct ordered r-tuple of labels;
    # by Thm. 4.9 its contribution at x=1 is at most 2^s.
    assert 2**s * math.perm(n, r) < 2**63
    for j in range(r, 0, -1):
        w = min(m + 1, max(1, r - j))
        if j != r and w <= m:
            assert not P[ids[j], w:].any()
        Z = np.zeros((rank.size, w), dtype=np.int64)
        Z[ids[j]] = P[ids[j], :w]
        stride = rank.size
        for d in rank.shape:
            stride //= d
            a = Z.reshape(-1, d, stride * w)
            if d == 2:
                a[:, 0] += a[:, 1]
            else:
                # For a fixed selection of occupancy u, a nested selection
                # of occupancy t has binom(2-u,t-u) realizations.
                a[:, 0] += 2 * a[:, 1] + a[:, 2]
                a[:, 1] += a[:, 2]
        for i in range(j):
            h, rows = j - i, ids[i]
            z = Z[rows]
            inc = np.zeros((len(rows), m + 1), dtype=np.int64)
            for b in range(min(h, m) + 1):
                l = min(w, m + 1 - b)
                inc[:, b:b+l] += z[:, :l]
            P[rows] -= (-1)**h * inc

    low = list(map(int, P[0]))
    H = [low[min(i, s-i)] for i in range(s + 1)]
    G = []
    for i, c in enumerate(low):
        G.append(c - sum(g * math.comb(s - 2*a, i-a) for a, g in enumerate(G)))
    assert all(H[i] == sum(g * math.comb(s-2*a, i-a) for a, g in enumerate(G)
                           if 0 <= i-a <= s-2*a) for i in range(s+1))

    # Independent constant-term check by the subset expansion of mu.
    copies = np.ones(rank.shape, dtype=np.int64)
    for axis, d in enumerate(es, 7):
        if d == 3:
            np.moveaxis(copies, axis, 0)[1] *= 2
    spanning = rank == r
    mu = int(np.sum(np.where(size[spanning] % 2, -1, 1) * copies[spanning]))
    assert low[0] == (-1)**r * mu > 0

    p = sp.Poly.from_list(H[::-1], x, domain=sp.QQ)
    V = sturm_ends(p)
    negative = V[0] - V[1]
    if negative != s:
        negative = sum(e * (a-b) for q, e in p.sqf_list()[1]
                       for a, b in [sturm_ends(q)])
    return dict(paving=False, girth=girth, G=G, V=V, negative=negative,
                H=H, flats=[int(copies.ravel()[rows].sum()) for rows in ids])

results = {k: {} for k in (2, 3, 4)}
failed = False
for mask in reps:
    for k in results:
        a = results[k][mask] = solve(mask, k)
        if mask == 127 or (not a["paving"] and a["negative"] != 6+k):
            print("mask", mask, "k", k, a, flush=True)
        if not a["paving"] and a["negative"] != 6+k:
            failed = True
            break
    if failed:
        break

if not failed:
    for k, cases in results.items():
        nonp = [a for a in cases.values() if not a["paving"]]
        print("k", k, "representatives", len(cases),
              "paving (mask,girth)", [(b,a["girth"]) for b,a in cases.items() if a["paving"]],
              "nonpaving labelled masks", sum(len(orbit(b)) for b,a in cases.items() if not a["paving"]),
              "girth histogram (nonpaving reps)", sorted(Counter(a["girth"] for a in nonp).items()),
              "Sturm endpoint histogram", sorted(Counter(a["V"] for a in nonp).items()))
        polys = [a["G"] for a in nonp]
        m = len(polys[0]) - 1
        grid = [Fraction(j,8) * Fraction(2)**e for e in range(-22,12) for j in range(8,16)]
        cert, start = [], 0
        for i in range(1, m):
            for t in range(start, len(grid)):
                z = grid[t]
                margin = min((-1)**i * sum(g[a] * (-z.numerator)**a * z.denominator**(m-a)
                                            for a in range(m+1)) for g in polys)
                if margin > 0:
                    cert.append((str(z), margin))
                    start = t + 1
                    break
            else:
                break
        print("common G(-z) separators (z,min signed scaled value)", cert,
              "min constant, min leading", min(g[0] for g in polys), min(g[-1] for g in polys),
              flush=True)
```
