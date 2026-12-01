```python
from math import comb
import sympy as sp

def interval(rank, lower):
    # Each entry counts subflats with the given augmented polynomial.
    F = [0] * (rank + 1)
    correction = F.copy()
    for count, f in lower:
        gap = rank - (len(f) - 1)
        assert gap > 0
        for i, c in enumerate(f):
            v = (-1)**gap * count * c
            correction[i + gap] += v
            for j in range(i, i + gap + 1):
                F[j] -= v
    H = [a + b for a, b in zip(F, correction)]
    assert H.pop() == 0 and H == H[::-1]
    return F, H

def spike(r):
    K = 1 << (r - 1)
    P = [[1]]
    W = {}
    for j in range(1, r):
        P.append(interval(j, [(comb(j, i), P[i]) for i in range(j)])[0])
    for j in range(1, r - 1):
        lower = [(2**i * comb(j, i), P[i]) for i in range(j + 1)]
        lower += [(comb(j, i), W[i]) for i in range(1, j)]
        W[j] = interval(j + 1, lower)[0]
    odd = interval(r - 1, [(comb(r, i), P[i]) for i in range(r - 1)])[0]
    fixed = [(2**i * comb(r, i), P[i]) for i in range(r - 1)]
    fixed += [(comb(r, i), W[i]) for i in W]
    def H(k):
        return interval(r, fixed + [(K - k, odd), (r*k, P[r - 1])])[1]
    return H

def eulerian(r):
    a = [1]
    for n in range(2, r + 1):
        b = [0] * n
        for i, c in enumerate(a):
            b[i] += (i + 1) * c
            b[i + 1] += (n - 1 - i) * c
        a = b
    return a

def gamma(h):
    d = len(h) - 1
    rem = h.copy()
    g = []
    for j in range(d//2 + 1):
        c = rem[j]
        g.append(c)
        for i in range(d - 2*j + 1):
            rem[i + j] -= c * comb(d - 2*j, i)
    assert not any(rem)
    return g

y = sp.Symbol("y")
def reflected(g):
    return sp.Poly.from_list([(-1)**i * g[i] for i in reversed(range(len(g)))],
                             gens=y, domain=sp.ZZ)

def choose_cut(lo, hi):
    powers = [sp.Integer(2)**e for e in sorted(range(-48, 49), key=abs)]
    for q in powers:
        if lo < q < hi:
            return q
    den = 1
    while True:
        num = int(lo*den) + 1
        if num < hi*den:
            return sp.Rational(num, den)
        den += 1

for r in range(7, 15):
    K = 2**(r - 1)
    H = spike(r)
    h0, h1, hK, A = H(0), H(1), H(K), eulerian(r)
    assert [b-a for a,b in zip(h0,h1)] == A
    assert hK == [a + K*b for a,b in zip(h0,A)]
    g0, gK, slope = map(gamma, (h0, hK, A))
    assert gK == [a + K*b for a,b in zip(g0,slope)]
    print("r", r, "K", K, "G0 ascending", g0, flush=True)
    endpoints = [reflected(g) for g in (g0, gK)]
    roots = [p.intervals(eps=sp.Rational(1, 10**12)) for p in endpoints]
    m = (r - 1)//2
    if not all(len(row) == m and all(a > 0 and mult == 1 for (a,b),mult in row)
               for row in roots):
        print("ENDPOINT ROOT EXCEPTION", roots)
        continue
    L, R = [[ab for ab,mult in row] for row in roots]
    gaps = [(max(a[1], b[1]), min(c[0], d[0]))
            for a,b,c,d in zip(L, R, L[1:], R[1:])]
    if any(lo >= hi for lo,hi in gaps):
        print("NO COMMON GAP", gaps)
        continue
    cuts = [choose_cut(lo, hi) for lo,hi in gaps]
    for p in endpoints:
        assert all((-1)**i * p.eval(q) > 0 for i,q in enumerate([0] + cuts))
        assert (-1)**m * p.LC() > 0 and p.degree() == m
    shift = "".join("+" if b[0] > a[1] else "-" if b[1] < a[0] else "?"
                    for a,b in zip(L,R))
    slope_ok = all((-1)**i * reflected(slope).eval(q) > 0
                   for i,q in enumerate([0] + cuts))
    print("certified t cuts", [-c for c in cuts], "change in root magnitudes", shift,
          "Eulerian slope also has these signs:", slope_ok, flush=True)
```
