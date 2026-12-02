```python
from collections import Counter
from functools import cache
from math import comb, factorial
import sympy as sp

@cache
def partitions(mask):
    if not mask:
        return ((),)
    bit = mask & -mask
    out = []
    for p in partitions(mask ^ bit):
        out.append((bit,) + p)
        for i in range(len(p)):
            out.append(p[:i] + (p[i] | bit,) + p[i+1:])
    return tuple(out)

types = [(0, 0)] + [(b, h) for b in range(1, 7) for h in range(1, b+1)
                     if b < 6 or h < 6]
idx = {s: i for i, s in enumerate(types)}
N = len(types)
trans = []
for b, h in types:
    marked = (1 << h) - 1
    full = (1 << b) - 1
    row = Counter()
    for A in range(full + 1):
        a = A.bit_count()
        if a == 1 and not (A & marked):
            continue
        for p in partitions(full ^ A):
            j = len(p)
            h2 = j if A else sum(bool(B & marked) or B.bit_count() > 1 for B in p)
            row[idx[j, h2], b-a-j] += 1
    trans.append(row)

def gamma_values(m):
    # Z and B aggregate zeta and Mobius over upper endpoints of each type.
    Z = [[0]*N for _ in types]
    B = [[0]*N for _ in types]
    for i, row in enumerate(trans):
        for (j, e), n in row.items():
            Z[i][j] += n * m**e
        assert Z[i][i] == 1 and not any(Z[i][i+1:])
        B[i][i] = 1
        for j in range(i):
            B[i][j] = -sum(Z[i][v]*B[v][j] for v in range(j, i))
    H = [[1]]
    for i in range(1, N):
        b = types[i][0]
        hi = [0]*b
        for j in range(i):
            d = b-types[j][0]
            if not d:
                continue
            # (chi^rev)^sgn = (mu^rev * zeta)^sgn
            c = [0]*(d+1)
            for v in range(j, i+1):
                c[b-types[v][0]] += (-1)**d * B[i][v]*Z[v][j]
            assert sum(c) == 0
            q = 0
            for s in range(d):
                q -= c[s]  # [x^s] kernel/(x-1)
                for t, ht in enumerate(H[j]):
                    hi[s+t] += q*ht
            assert q == c[d]
        H.append(hi)
    out = []
    for k in range(1, 6):
        h = H[idx[6, k]]
        a = h[0]
        u = h[1]-5*a
        v = h[2]-10*a-3*u
        g = (a, u, v)
        assert h == [sum(g[j]*comb(5-2*j, s-j) for j in range(3)
                         if 0 <= s-j <= 5-2*j) for s in range(6)]
        out.append(g)
    return out

m = sp.symbols("m")
def interpolate(values):
    diffs = list(values)
    basis = 1
    result = 0
    for i in range(len(values)):
        result += sp.Rational(diffs[0], factorial(i))*basis
        basis *= m-(2+i)
        diffs = [b-a for a, b in zip(diffs, diffs[1:])]
    return sp.Poly(result, m, domain=sp.ZZ)

def variations(seq):
    signs = [sp.sign(s) for s in seq if s != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

data = [gamma_values(i) for i in range(2, 13)]
G = []
for k in range(1, 6):
    rows = [z[k-1] for z in data]
    g = [interpolate([r[j] for r in rows]) for j in range(3)]
    D = interpolate([u*u-4*a*v for a, u, v in rows])
    assert max(p.degree() for p in g) <= 5 and D == g[1]**2-4*g[0]*g[2]
    G.append(g)
    st = D.sqf_part().to_field().sturm()
    V2 = variations([p.eval(2) for p in st])
    Vinf = variations([p.LC() for p in st])
    shifted = D.shift(2)
    print("k, gamma(2), D(2), deg(D), V(2), V(+inf), min coeff of D(m+2):",
          k, rows[0], D.eval(2), D.degree(), V2, Vinf, min(shifted.all_coeffs()))
    if V2 != Vinf or D.eval(2) <= 0:
        print("root isolation on [2,infinity):", D.intervals(inf=2, eps=sp.Rational(1,100)))
delta = [b-a for a, b in zip(G[0], G[1])]
affine = all(G[k-1] == [p+(k-1)*d for p, d in zip(G[0], delta)] for k in range(1, 6))
print("gamma affine in k:", affine)
for label, polys in ([("k=1", G[0]), ("increment per mark", delta)] if affine
                     else [(f"k={i+1}", g) for i, g in enumerate(G)]):
    print(label, "gamma polynomials in m, ascending coefficients:",
          [[p.nth(i) for i in range(6)] for p in polys])
```
