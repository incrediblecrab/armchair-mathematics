```python
from math import comb
from fractions import Fraction
import sympy as sp

t = sp.Symbol("t")

def dual_chow(r, m):
    Q = 1 << (r - 1)
    types = ([("P", k, k) for k in range(r - 1)]
             + [("L", k, k + 1) for k in range(1, r - 1)]
             + ([("O", r, r - 1)] if m < Q else [])
             + ([("P", r - 1, r - 1)] if m else [])
             + [("T", r, r)])
    types.sort(key=lambda a: a[2])
    n = len(types)

    # Z[i,j] counts flats of type i below one fixed flat of type j.
    def count(i, j):
        if i == j:
            return 1
        a, k, h = types[i]
        b, l, g = types[j]
        if h >= g:
            return 0
        if b == "T":
            if a == "P":
                return r * m if k == r - 1 else comb(r, k) * 2**k
            return comb(r, k) if a == "L" else Q - m
        if b == "L" and k <= l:
            if a == "L":
                return comb(l, k)
            if a == "P":
                return comb(l, k) * 2**k
        if a == "P" and b in ("P", "O") and k <= l:
            return comb(l, k)
        return 0

    Z = [[count(i, j) for j in range(n)] for i in range(n)]
    M = [[int(i == j) for j in range(n)] for i in range(n)]
    H = [[1]]
    for j in range(1, n):
        g = types[j][2]
        hj = [0] * g
        for i in range(j):
            h = types[i][2]
            M[i][j] = -sum(M[i][k] * Z[k][j] for k in range(i, j))
            d = g - h
            if not d:
                assert M[i][j] == 0
                continue
            # Coefficients of the aggregated reversed characteristic kernel.
            c = [0] * (d + 1)
            for k in range(i, j + 1):
                c[types[k][2] - h] += M[i][k] * Z[k][j]
            assert sum(c) == 0
            acc = 0
            for b in range(d):
                acc -= c[b]  # divide by x-1 in ascending order
                q = (-1)**d * acc
                if q:
                    for a, v in enumerate(H[i]):
                        hj[a + b] += v * q
        assert hj == hj[::-1]
        H.append(hj)
    return H[-1]

def gamma(h):
    n = len(h) - 1
    rest = h[:]
    out = []
    for i in range(n // 2 + 1):
        v = rest[i]
        out.append(v)
        for k in range(n - 2*i + 1):
            rest[i+k] -= v * comb(n - 2*i, k)
    assert not any(rest)
    return out

def eulerian(r):
    a = [1]
    for n in range(2, r + 1):
        a = [(k+1)*(a[k] if k < len(a) else 0)
             + (n-k)*(a[k-1] if k else 0) for k in range(n)]
    return a

def brackets(g):
    p = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)
    boxes = p.intervals(eps=sp.Rational(1, 10**20))
    if len(boxes) != p.degree() or any(m != 1 or b >= 0 for (a,b),m in boxes):
        return None
    return [(Fraction(a), Fraction(b)) for (a,b),m in boxes]

def separator(lo, hi):
    # Simplest positive rational strictly between lo and hi.
    k = lo.numerator // lo.denominator
    if k + 1 < hi:
        return Fraction(k + 1)
    if lo == k:
        v = 1 / (hi - k)
        return k + Fraction(1, v.numerator // v.denominator + 1)
    return k + 1 / separator(1 / (hi - k), 1 / (lo - k))

def value(g, q):
    v = 0
    for c in reversed(g):
        v = v*q + c
    return v

covered = 0
for r in range(7, 26, 2):
    Q = 1 << (r-1)
    h0, hQ = dual_chow(r, 0), dual_chow(r, Q)
    step = eulerian(r)
    assert all(b-a == Q*c for a,b,c in zip(h0,hQ,step))
    g0, gQ = gamma(h0), gamma(hQ)
    d = (r-1)//2
    assert min(g0 + gQ) > 0 and len(g0) == len(gQ) == d+1
    A, B = brackets(g0), brackets(gQ)
    if A is None or B is None:
        print("ENDPOINT NEEDS STURM", r, g0, gQ, flush=True)
        continue
    cuts = []
    for i in range(d-1):
        lo = max(A[i][1], B[i][1])
        hi = min(A[i+1][0], B[i+1][0])
        if lo >= hi:
            break
        cuts.append(-separator(-hi, -lo))
    if len(cuts) != d-1:
        print("NO COMMON GAP", r, len(cuts), "G0", g0, "delta", gamma(step), flush=True)
        continue
    for g in (g0, gQ):
        assert all((-1)**(d-i-1)*value(g,q) > 0 for i,q in enumerate(cuts))
    covered += Q+1
    print("r", r, "m=0..", Q, "d", d, "cuts", ",".join(map(str,cuts)), flush=True)
    if r in (7,25):
        print("checkpoint", r, "G0", g0, "delta", gamma(step), flush=True)
print("certified integer (r,m) cases:", covered)
```
