```python
from itertools import combinations
from fractions import Fraction
from functools import lru_cache
import numpy as np
import sympy as sp

def codes(M, q):
    n = M.shape[-1] * M.shape[-2]
    return M.reshape(M.shape[:-2] + (n,)) @ (q ** np.arange(n, dtype=np.int64))

@lru_cache(None)
def rrefs(n, k, q):
    blocks = []
    for piv in combinations(range(n), k):
        free = [(i, j) for i, p in enumerate(piv)
                for j in range(p + 1, n) if j not in piv]
        a = np.arange(q ** len(free), dtype=np.int32)
        m = np.zeros((len(a), k, n), dtype=np.int16)
        for i, p in enumerate(piv):
            m[:, i, p] = 1
        for i, j in free:
            m[:, i, j] = a % q
            a = a // q
        blocks.append(m)
    m = np.concatenate(blocks)
    return m[np.argsort(codes(m, q))]

def experiment(q):
    amb = {j: rrefs(5, j, q) for j in range(1, 5)}
    print("q =", q, "ambient rank counts:", [1] + [len(a) for a in amb.values()] + [1])
    sub = {}
    for j in range(2, 5):
        for i in range(1, j):
            local = rrefs(j, i, q)
            keys = codes(amb[i], q)
            ids = np.empty((len(amb[j]), len(local)), dtype=np.int32)
            for b in range(0, len(ids), 128):
                # An intrinsic RREF times the ambient RREF is already in RREF.
                lifted = (local[None] @ amb[j][b:b+128, None]) % q
                v = codes(lifted, q)
                idx = np.searchsorted(keys, v)
                assert np.array_equal(keys[idx], v)
                ids[b:b+128] = idx
            sub[j, i] = ids

    z, a, b, c, d = amb[1][:, 0].T
    det = (a*d - b*c) % q
    slope = np.full(len(z), q, dtype=np.int16)
    u, v = np.where((a != 0) | (c != 0), a, b), np.where((a != 0) | (c != 0), c, d)
    for k in range(1, q):
        slope[u == k] = (v[u == k] * pow(k, -1, q)) % q

    def flats(D, s):
        keep = {1: ((z == 1) & np.isin(det, D)) |
                   ((z == 0) & (det == 0) & (slope < s))}
        n = len([h for h in D if h]) * q*(q*q-1)
        n += (0 in D) * (q**3 + q*q - q) + s*(q+1)
        assert keep[1].sum() == n
        for j in range(2, 5):
            # Spanned iff it contains two distinct spanned codimension-one spaces.
            keep[j] = keep[j-1][sub[j, j-1]].sum(axis=1) >= 2
        assert keep[4].sum() >= 2
        return keep

    def flags(keep):
        f, dp = [1], {}
        for m in range(1, 16):
            j = m.bit_length()
            p = m ^ (1 << (j-1))
            w = keep[j]
            if p:
                w = w * dp[p][sub[j, p.bit_length()]].sum(axis=1)
            dp[m] = w
            f.append(int(w.sum()))
        h = f.copy()
        for bit in (1, 2, 4, 8):
            for m in range(16):
                if m & bit:
                    h[m] -= h[m ^ bit]
        assert min(h) >= 0
        return f, (h[15], h[14] + h[13] + h[11], h[10])

    def kernel_value(keep, x):
        # Z(y)_UV = y^(rank V - rank U) on comparable flats.
        # Signed reverse chi = Z(-x)^(-1) Z(-1); hence H* = T^(-1) Z(-x),
        # T_UV = (-1)^e (1+x+...+x^e), e = rank V - rank U.
        t = [(-1)**e * sum(x**k for k in range(e+1)) for e in range(6)]
        row, sums = {}, [1]
        for j in range(1, 5):
            w = np.full(len(keep[j]), -t[j], dtype=np.int64)
            for i in range(1, j):
                w -= t[j-i] * row[i][sub[j, i]].sum(axis=1)
            row[j] = w * keep[j]
            sums.append(int(row[j].sum()))
        sums.append(-sum(sums[i]*t[5-i] for i in range(5)))
        return sum(v*(-x)**(5-i) for i, v in enumerate(sums))

    # Include zero as a possible determinant, and separately track D avoiding zero.
    reps = sorted({min(tuple(sorted(k*x % q for x in D)) for k in range(1, q))
                   for size in range(1, q+1)
                   for D in combinations(range(q), size)})
    rows = []
    for D in reps:
        group = []
        for s in range(2, q+2):
            f, (A, B, C) = flags(flats(D, s))
            assert min(A, B, C) > 0
            R = Fraction(B*B, A*C)
            group.append((R, D, s, A, B, C, f))
        rows.extend(group)
        best = min(group)
        print("D", D, "ratios by increasing s:", [round(float(r[0]), 5) for r in group],
              "exact group minimum", str(best[0]), "s", best[2])
        if q == 5 and D in ((1, 2), (1, 4)):
            print("equal-size comparison at s=2: (n, lines, A, B, C) =",
                  (group[0][6][1], group[0][6][2], *group[0][3:6]))

    bests = [min(rows), min(r for r in rows if 0 not in r[1])]
    print("cases", len(rows), "avoiding zero", sum(0 not in r[1] for r in rows),
          "below 8", sum(r[0] < 8 for r in rows), "below 4", sum(r[0] < 4 for r in rows))
    print("minimizers (all; avoiding zero):", [(r[1], r[2], str(r[0])) for r in bests])
    X = sp.Symbol("x")
    checked = set()
    for R, D, s, A, B, C, f in bests + [r for r in rows if r[0] <= 4]:
        if (D, s) in checked:
            continue
        checked.add((D, s))
        keep = flats(D, s)
        H = sp.Poly(sp.interpolate([(x, kernel_value(keep, x)) for x in (-2,-1,0,1,2,3)], X), X)
        assert H == sp.Poly(A*(1+X)**4 + B*X*(1+X)**2 + C*X**2, X)
        print("certificate q,D,s", (q,D,s), "flags in binary mask order", f,
              "(A,B,C)", (A,B,C), "B^2-4AC", B*B-4*A*C,
              "kernel H ascending", H.all_coeffs()[::-1],
              "distinct negative roots", H.sqf_part().count_roots(-sp.oo, 0), flush=True)
    return q, bests[0][0], bests[0][1:6]

out = [experiment(q) for q in (3, 5)]
print("global minimum (q, ratio, (D,s,A,B,C)):", min(out, key=lambda r: r[1]))
```
