```python
from itertools import combinations
from math import comb, perm
import numpy as np
import sympy as sp

V = [(i, j) for i in range(1, 5) for j in range(1, 5) if i != j]
E = []
for i in range(1, 5):
    a, b, c = [k for k, v in enumerate(V) if v[0] == i]
    E.extend([(a, b), (b, c), (a, c)])
for i, j in combinations(range(1, 5), 2):
    E.append((V.index((i, j)), V.index((j, i))))

n = len(E)
N = 1 << n
masks = np.arange(N, dtype=np.int32)
triangle_union = (1 << 12) - 1
x = sp.Symbol("x")
assert n == 18 and perm(18, 12) < 2**63

def ranks(code, kind):
    # Positive spanning tree: both path edges of each triangle, then bridges 12,13,14.
    neg = sum(1 << j for j in (2, 5, 8, 11)) | (code << 15)
    basis = [None] * 13
    if kind == "L":
        cols = [(1 << u) | (1 << v) | (((neg >> j) & 1) << 12)
                for j, (u, v) in enumerate(E)]
        def insert(j):
            w = cols[j]
            while w:
                p = w.bit_length() - 1
                if basis[p] is None:
                    basis[p] = w
                    return p
                w ^= basis[p]
            return -1
    else:
        # Exact rational elimination. A normalized column is e_p-s*e_q;
        # q=-1,s=0 denotes the singleton e_p.
        cols = [(max(u, v), min(u, v), -1 if neg & (1 << j) else 1)
                for j, (u, v) in enumerate(E)]
        def insert(j):
            p, q, s = cols[j]
            while basis[p] is not None:
                h, a = basis[p]
                if h == q:
                    if a == s:
                        return -1
                    p, q, s = h, -1, 0
                else:
                    p, q, s = max(h, q), min(h, q), a * s
            basis[p] = (q, s)
            return p

    out = bytearray(N)
    def visit(start, mask, rank):
        for j in range(start, n):
            p = insert(j)
            new = mask | (1 << j)
            r = rank + (p >= 0)
            out[new] = r
            if j + 1 < n:
                visit(j + 1, new, r)
            if p >= 0:
                basis[p] = None
    visit(0, 0, 0)
    return np.frombuffer(out, dtype=np.uint8)

def gamma(rk, kind):
    cl = masks.copy()
    for j in range(n):
        bit = 1 << j
        r = rk.reshape(-1, 2, bit)
        cl.reshape(-1, 2, bit)[:, 0, :] |= (r[:, 0, :] == r[:, 1, :]).astype(np.int32) * bit
    R = int(rk[-1])
    assert R == 12
    assert int(rk[triangle_union]) == (9 if kind == "L" else 12)
    assert int(cl[triangle_union]) == (triangle_union if kind == "L" else N - 1)
    flats = masks[cl == masks]
    levels = [flats[rk[flats] == k] for k in range(R + 1)]
    loc = np.empty(N, dtype=np.int32)
    for level in levels:
        loc[level] = np.arange(len(level), dtype=np.int32)

    # Incoming chains by last label, flat, and number of ascents.
    # D includes one-edge chains; A means the last comparison was an ascent.
    D = np.zeros((n, len(levels[1]), 1), dtype=np.int64)
    A = np.zeros_like(D)
    for j in range(n):
        D[j, loc[cl[1 << j]], 0] = 1
    for k in range(1, R):
        F = levels[k]
        width = D.shape[2]
        newwidth = min(5, (k + 1) // 2) + 1
        newD = np.zeros((n, len(levels[k + 1]), newwidth), dtype=np.int64)
        newA = np.zeros_like(newD)
        greater = D.sum(axis=0) + A.sum(axis=0)
        smallerD = np.zeros_like(greater)
        for j in range(n):
            greater -= D[j]
            greater -= A[j]
            bit = 1 << j
            U = cl[F | bit]
            delta = U ^ F
            src = np.flatnonzero((delta & -delta) == bit)
            dst = loc[U[src]]
            np.add.at(newD[j, :, :width], dst, greater[src])
            if k + 1 < R:
                w = min(width, newwidth - 1)
                np.add.at(newA[j, :, 1:1+w], dst, smallerD[src, :w])
            smallerD += D[j]
        D, A = newD, newA
    g = list(map(int, D[:, 0, :].sum(axis=0)))
    # Independent constant-term check: subset expansion of the characteristic polynomial.
    spanning = masks[rk == R]
    mu = sum((-1)**int(m).bit_count() for m in spanning)
    assert g[0] == (-1)**R * mu
    return len(flats), g

def certificate(poly):
    a = poly.sqf_part()
    seq = [a, a.diff()]
    while seq[-1].degree() > 0:
        u, v = seq[-2:]
        w = u.prem(v)
        if v.LC() < 0 and (u.degree() - v.degree() + 1) % 2:
            w = -w
        assert not w.is_zero
        seq.append((-w).primitive()[1])
    def variations(values):
        signs = [z > 0 for z in map(int, values) if z != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (a.degree(),
            variations([(-1)**p.degree() * p.LC() for p in seq]),
            variations([p.eval(0) for p in seq]),
            variations([p.LC() for p in seq]))

print("code bit 0,1,2 negates bridge 23,24,34 respectively; L=lift, F=frame")
print("code kind flats gamma[0:6]  (sqf degree,V(-inf),V(0),V(+inf)) for G,H*")
for code in range(8):
    for kind in ("L", "F"):
        nf, g = gamma(ranks(code, kind), kind)
        h = [sum(a * comb(11-2*j, k-j) for j, a in enumerate(g)
                 if 0 <= k-j <= 11-2*j) for k in range(12)]
        G, H = [sp.Poly.from_list(c[::-1], gens=x, domain=sp.ZZ) for c in (g, h)]
        print(code, kind, nf, g, certificate(G), certificate(H), flush=True)
```
