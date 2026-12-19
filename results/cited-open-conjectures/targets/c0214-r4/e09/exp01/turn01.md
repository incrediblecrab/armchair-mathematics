```python
from math import comb
from fractions import Fraction
from time import monotonic
import numpy as np

def parts(a):
    return tuple(i for i in range(a.bit_length(), 0, -1) if a & (1 << (i-1)))

def edges(a, W, up):
    moves = []
    if up and not a & 1:
        moves.append(1)
    if not up and a & 1:
        moves.append(1)
    for j in range(W-1):
        if (a >> j) & 3 == (1 if up else 2):
            moves.append(3 << j)
    groups = [[a]]
    for m in moves:
        groups.append([])
        for r in range(len(groups)-1, 0, -1):
            groups[r].extend(v ^ m for v in groups[r-1])
    return groups[1:]

def negative_point(B):
    import sympy as sp
    z = sp.Symbol("z")
    i = next(i for i, b in enumerate(B) if b)
    f = sp.Poly.from_list(B[i:][::-1], z, domain=sp.ZZ)
    eps = sp.Rational(1, 4)
    while True:
        roots = [iv for iv, mult in f.intervals(inf=0, eps=eps)]
        if (not roots or roots[0][0] > 0) and all(
            a[1] < b[0] for a, b in zip(roots, roots[1:])
        ):
            break
        eps /= 4
    left = 0
    for lo, hi in roots + [(left + 2 + (roots[-1][1] if roots else 0), None)]:
        q = sp.Rational(left + lo, 2)
        if f.eval(q) < 0:
            return Fraction(q / (1 + q))
        left = hi
    return None

def search(w, limit):
    start = monotonic()
    W, N = w-1, 1 << (w-1)
    S = 104
    base = 1 << S
    maxn = w*(w+1)//2
    assert maxn + w + 8 < S-1
    powers = [(1+base)**j for j in range(maxn)]
    # A whole polynomial is evaluated at base. The forbidden bits test
    # nonnegativity and the bound |B_i| < 2^(n+6) simultaneously.
    forbidden = [0] + [
        ((base-1) ^ ((1 << (n+6))-1)) * ((base**n-1)//(base-1))
        for n in range(1, maxn+1)
    ]
    def unpack(v, n):
        out = []
        for _ in range(n):
            c = v % base
            if c >= base//2:
                c -= base
            out.append(c)
            v = (v-c) >> S
        assert v == 0
        return out

    Q = [parts(a) for a in range(N)]
    rank = list(map(sum, Q))
    L = np.zeros((N, w), dtype=np.int16)
    L[:, 0] = w
    for a, q in enumerate(Q):
        L[a, 1:len(q)+1] = q
    U = [edges(a, W, True) for a in range(N)]
    D = [edges(a, W, False) for a in range(N)]
    release = [[] for _ in Q]
    for a, ds in enumerate(D):
        release[min((i for g in ds for i in g), default=a)].append(a)
    rows = [None]*N
    connected = disconnected = mixed = 0
    best = None
    bestnum = 0
    bestdeg = 0
    bestcount = 0

    # A is the zeta matrix on Q. The cross-block of the width-w zeta
    # matrix is J A, where J[a,b]=1[b=tail(a)]. At t=0 the pinned
    # polynomial at integer u is A^u J A^(-u). Its Newton transform H
    # therefore satisfies x A^(-1)H + (1-x)H A^(-1) = A^(-1)J.
    # A^(-1) adds/removes subsets of available corners, with sign (-1)^r.
    # Substitute x=z/(1+z) and multiply each entry by (1+z)^(n-1).
    for a in range(N-1, -1, -1):
        mu = Q[a]
        inner = np.zeros(w, dtype=np.int16)
        inner[:len(mu)] = mu
        valid = (L >= inner).all(axis=1)
        active = L > inner
        breaks = (active[:, 1:] &
                  (~active[:, :-1] | (L[:, 1:] < inner[:-1]))).any(axis=1)
        good = valid & ~breaks
        disconnected += int((valid & breaks).sum())
        connected += int(good.sum())
        row = rows[a] = [0]*N
        us = [tuple(rows[i] for i in group) for group in U[a]]
        rhs = [0]*N
        def tail(i):
            return i ^ (1 << (i.bit_length()-1)) if i else 0
        rhs[tail(a)] = 1
        for r, group in enumerate(U[a], 1):
            sign = (-1)**r
            for i in group:
                rhs[tail(i)] += sign
        for j in np.flatnonzero(good).tolist():
            n = w + rank[j] - rank[a]
            ds = D[j]
            # Horner in -(1+z) accounts for r-1 degrees of elevation
            # when a rook strip of r cells is removed.
            v = 0
            for k in range(max(len(us), len(ds))-1, -1, -1):
                l = sum(rr[j] for rr in us[k]) if k < len(us) else 0
                r = sum(map(row.__getitem__, ds[k])) if k < len(ds) else 0
                v = (l << S) + r - v - (v << S)
            if rhs[j]:
                v += rhs[j]*powers[n-1]
            row[j] = v
            # By induction each lower coefficient is < 2^(n-r+6) in
            # magnitude. Elevation costs <= 2^(r-1), and each side has
            # < 2^w terms. Hence centered digits cannot alias modulo base.
            if v < 0 or v & forbidden[n]:
                B = unpack(v, n)
                assert max(map(abs, B)) < 1 << (n+6)
                if min(B) < 0:
                    mixed += 1
                    p = negative_point(B)
                    if p is not None:
                        print("NEGATIVE", (w,)+Q[j], mu, "p", p, "B", B, flush=True)
                        return False
            assert v != 0, ("zero connected density", (w,)+Q[j], mu)
            # Sum of coefficients (signed even for mixed cases) is strictly
            # smaller in magnitude than base/2, by the checked digit bound.
            total = v % (base-1)
            if total > base//2:
                total -= base-1
            cmp = (total << bestdeg) - (bestnum << (n-1))
            if best is None or cmp < 0:
                best = ((w,)+Q[j], mu)
                bestnum, bestdeg, bestcount = total, n-1, 1
            elif cmp == 0:
                bestcount += 1
            if a == 0 and j == 0:
                assert v == base**(w-1)           # one horizontal row
            if a == N-1 and j == N-1:
                assert v == 1                     # one vertical column
            if a == 0 and j == N-1:
                B = unpack(v, n)
                slope = sum(Fraction(c, n*comb(n-1,i)) for i,c in enumerate(B))
                assert slope == Fraction(2**w, w*comb(2*w,w))
                print("full staircase", w, "slope", slope, "H(1/2)",
                      Fraction(total, 1 << (n-1)), flush=True)
        for i in release[a]:
            rows[i] = None
        if a % 128 == 0 and monotonic()-start > limit and a:
            print("PARTIAL", w, "inner masks completed", (a, N-1),
                  "connected/disconnected/mixed", connected, disconnected, mixed,
                  "minimum H(1/2)", Fraction(bestnum, 1 << bestdeg), best, flush=True)
            return False
    print("EXHAUSTED", w, "connected/disconnected/mixed", connected, disconnected, mixed,
          "minimum H(1/2)", Fraction(bestnum, 1 << bestdeg),
          "multiplicity", bestcount, "example", best,
          "seconds", round(monotonic()-start, 2), flush=True)
    return True

begin = monotonic()
if search(11, 265):
    search(12, max(1, 275-(monotonic()-begin)))
```
