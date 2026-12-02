```python
from functools import cache
from math import comb
import sympy as S

t, z = S.symbols("t z")
def T(e):
    return S.Poly(e, t, domain=S.ZZ)

zero, one = T(0), T(1)

@cache
def gaussian(n, d):
    if d == 0 or d == n:
        return one
    return gaussian(n-1, d-1) + T(t**d)*gaussian(n-1, d)

@cache
def P(n):
    if n == 0:
        return [one]
    row = [one] + [zero]*(n-1)
    for d in range(2, n+1):
        for i, a in enumerate(P(n-d)):
            v = gaussian(n, d)*a
            for k in range(1, d):
                row[i+k] += v
    assert row == row[::-1]
    return row

def K(n):
    row = P(n).copy()
    out = []
    for j in range((n-1)//2+1):
        g = row[j]
        a = g.exquo(T(t**j))
        assert a.eval(0) == comb(n-1-j, j)
        assert all(c >= 0 for c in a.all_coeffs())
        out.append(a)
        for k in range(n-2*j):
            row[j+k] -= g.mul_ground(comb(n-1-2*j, k))
    assert not any(row)
    return out

def variations(values):
    signs = [v > 0 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def interval_variations(f):
    # Coefficients of 2^D (1+u)^D f(u/(2(1+u))).
    D = f.degree()
    a = [int(f.nth(i)) << (D-i) for i in range(D+1)]
    return variations(sum(a[i]*comb(D-i, k-i) for i in range(k+1))
                      for k in range(D+1))

for n in range(1, 11):
    a = K(n)
    m = len(a)-1
    F = S.Poly.from_list([v.as_expr() for v in reversed(a)],
                         z, domain=S.ZZ[t])
    F2 = S.Poly.from_list([v.eval(S.Rational(1, 2)) for v in reversed(a)],
                          z, domain=S.QQ)
    sq = F2.sqf_part()
    roots = int(sq.count_roots(-S.oo, 0)) if m else 0
    print("r", n, "K-degree", m, "q=2: (negative distinct, sqf degree)",
          (roots, sq.degree()), flush=True)
    if n == 5:
        print("K_5 ascending in z:", [v.as_expr() for v in a], flush=True)
    if m < 2:
        continue
    D = T(F.discriminant())
    assert D.eval(0) != 0
    half = D.eval(S.Rational(1, 2))
    V = interval_variations(D)
    print("  disc t-degree", D.degree(), "Descartes variations on (0,1/2)", V,
          "endpoint signs", (S.sign(D.eval(0)), S.sign(half)), flush=True)
    if V:
        print("  exact isolators (interval, multiplicity):",
              D.intervals(inf=0, sup=S.Rational(1, 2), eps=S.Rational(1, 10**8)),
              flush=True)
```
