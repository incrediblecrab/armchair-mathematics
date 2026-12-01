```python
from itertools import product, combinations
from math import comb
import numpy as np
import sympy as sp

t, s = sp.symbols("t s")  # s = m - 2
relaxed_line = sum(1 << (v - 1) for v in (4, 2, 6))

def end_table(nonfano, dual, mark):
    rank = []
    for S in range(128):
        span = {0}
        for v in range(1, 8):
            if S & (1 << (v - 1)):
                span |= {w ^ v for w in span}
        rank.append(len(span).bit_length() - 1 + int(nonfano and S == relaxed_line))
    assert sum(S.bit_count() == rank[S] == 3 for S in range(128)) == 28 + nonfano
    if dual:
        rank = [S.bit_count() - rank[127] + rank[127 ^ S] for S in range(128)]
    p = 1 << (mark - 1)
    bits = [1 << i for i in range(7) if (1 << i) != p]
    masks = [sum(b for i, b in enumerate(bits) if S & (1 << i)) for S in range(64)]
    return (np.array([rank[S] for S in masks]),
            np.array([rank[S] == rank[S | p] for S in masks]))

def compute(L, R, m):
    n = 12 + m
    size = 1 << n
    I = np.arange(size)
    a, b = I & 63, (I >> 6) & 63
    k = np.array([z.bit_count() for z in range(1 << m)])[I >> 12]
    la, lp = L[0][a], L[1][a]
    rb, rq = R[0][b], R[1][b]

    # First 2-sum, without and with the second attachment point.
    pre = la + np.minimum(k, 2) - (lp & (k >= 2))
    preq = la + np.minimum(k + 1, 2) - (lp & (k + 1 >= 2))
    rank = pre + rb - ((pre == preq) & rq)
    assert np.array_equal(rank, la + rb + np.minimum(k, 2 - lp.astype(int) - rq))
    r = int(rank[-1])

    flat = np.ones(size, dtype=bool)
    for i in range(n):
        bit = 1 << i
        flat &= ((I & bit) != 0) | (rank[I | bit] > rank)
    F = [I[flat & (rank == j)] for j in range(r + 1)]
    assert F[0].tolist() == [0] and F[r].tolist() == [size - 1]

    # Top column of C H* = A. Object arrays use unbounded Python integers.
    H = [np.zeros((len(F[j]), r - j + 1), dtype=object) for j in range(r + 1)]
    for j in range(r + 1):
        H[j][:, -1] = (-1)**(r - j)
    for u in range(r, 0, -1):
        w = r - u + 1
        z = np.zeros((size, w), dtype=object)
        z[F[u]] = H[u]
        for i in range(n):
            v = z.reshape(-1, 2, 1 << i, w)
            v[:, 0] += v[:, 1]
        for j in range(u):
            gap = u - j
            hsum = z[F[j]] * (-1)**(gap + 1)
            for shift in range(gap + 1):
                H[j][:, shift:shift+w] += hsum

    assert H[0][0, -1] == 0
    h = H[0][0, :-1].tolist()
    assert h == h[::-1]
    assert h[0] == (-1)**r * sum((-1)**int(S).bit_count() for S in I[rank == r])
    gam = []
    for i in range((r - 1)//2 + 1):
        g = h[i]
        gam.append(g)
        for j in range(r - 2*i):
            h[i+j] -= g * comb(r - 1 - 2*i, j)
    assert not any(h)
    return sum(map(len, F)), tuple(gam)

def poly(g):
    return sum(c * t**i for i, c in enumerate(g))

cases = []
for ld, rd, mark in product((False, True), (False, True), (4, 1)):
    L, R = end_table(False, ld, 4), end_table(True, rd, mark)
    data = [compute(L, R, m) for m in (1, 2, 3)]
    g1, g2, g3 = [g for _, g in data]
    dg = tuple(b-a for a, b in zip(g2, g3))
    P1, P2, D = map(poly, (g1, g2, dg))
    P = P2 + s*D
    disc = sp.Poly(sp.discriminant(P, t), s)
    lc = sp.Poly(sp.Poly(P, t).LC(), s)
    neg1 = sp.Poly(P1, t).sqf_part().count_roots(-sp.oo, 0)
    neg2 = sp.Poly(P2, t).sqf_part().count_roots(-sp.oo, 0)
    key = ("F*" if ld else "F", "N*" if rd else "N", f"{mark:03b}")
    print(key, "flats", [f for f, _ in data], "G1", g1, "G2", g2, "D", dg,
          "negative_root_counts_m1_m2", (neg1, neg2),
          "min_disc_coeff_s", min(disc.all_coeffs()),
          "lc_roots_s>=0", lc.intervals(inf=0),
          "disc_roots_s>=0", disc.intervals(inf=0), flush=True)
    cases.append((len(g2)-1, key, (P1, P2, D)))

# Seek shared, exact rational separators for all cases of each degree.
points = sorted({-sp.Integer(2)**e for e in range(-12, 6)})
for d in sorted({c[0] for c in cases}):
    polys = [p for deg, _, triple in cases if deg == d for p in triple]
    good = []
    for q in points:
        signs = {sp.sign(p.subs(t, q)) for p in polys}
        if len(signs) == 1:
            good.append((q, signs.pop()))
    choices = [qs for qs in combinations(good, d-1)
               if all(sign == (-1)**(d-i) for i, (_, sign) in enumerate(qs, 1))]
    if choices:
        qs = min(choices, key=lambda a: sum(abs(q.p) + q.q for q, _ in a))
        print("degree", d, "shared separators", qs,
              "minimum signed values",
              [min(sign*p.subs(t, q) for p in polys) for q, sign in qs])
    else:
        print("degree", d, "no shared dyadic separators")
```
