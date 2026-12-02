```python
from functools import cache
from math import comb
import sympy as S
from sympy.polys.rings import ring

R, Q = ring("q", S.ZZ)
q = Q.as_expr()
m = S.Symbol("m")

@cache
def gaussian(n, k):
    if not 0 <= k <= n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    return gaussian(n-1, k-1) + Q**k * gaussian(n-1, k)

def rank(A):
    w, s, i = A
    return w + max(0, i)

def below(A, B, labels):
    # Number of B-flats in one A-flat. Index -1 means the flat spans D.
    w, s, i = A
    u, v, j = B
    if not (v <= s and 0 <= u-v <= w-s):
        return R.zero
    cap = labels if i == -1 else i
    if j > cap:
        return R.zero
    choices = 1 if j == -1 else comb(cap, j)
    return choices * Q**((u-v)*(s-v)) * gaussian(s, v) * gaussian(w-s, u-v)

def gamma(labels):
    states = sorted(((w, s, i)
                     for s in range(4) for w in range(s, s+4)
                     for i in ([-1] if s == 3 else range(min(labels, 2-s)+1))),
                    key=rank)
    # From the definitions: U=(zeta^rev)^sgn, Z=zeta^sgn, K=U^{-1} Z.
    # H*=(1-x)(K-x delta)^{-1}=B^{-1} U, B=(Z-x U)/(1-x).
    # Thus B_XY=(-1)^d(1+x+...+x^d), U_XY=(-x)^d.
    F = {}
    for A in states:
        r = rank(A)
        f = [R.zero for _ in range(r+1)]
        if r == 0:
            f[0] = R.one
        for T, ft in F.items():
            d = r-rank(T)
            if d <= 0:
                continue
            weight = (-1)**d * below(A, T, labels)
            if weight:
                for k, c in enumerate(ft):
                    term = weight*c
                    for j in range(k, k+d+1):
                        f[j] = f[j] - term
        F[A] = f
    top = (6, 3, -1)
    h = [R.zero for _ in range(7)]
    for T, ft in F.items():
        d = 6-rank(T)
        weight = (-1)**d * below(top, T, labels)
        for k, c in enumerate(ft):
            h[d+k] = h[d+k] + weight*c
    assert not h[6] and h[:6] == h[5::-1]
    a = h[0]
    b = h[1]-5*a
    return a, b, h[2]-10*a-3*b

rows = [gamma(i) for i in range(3)]
assert rows[0][0] == Q**15
G = []
for k in range(3):
    a, b, c = (row[k] for row in rows)
    coeff = [v.as_expr() for v in (a, b-a, c-2*b+a)]
    print("gamma", k, "in basis 1,m,binom(m,2):", [S.factor(v) for v in coeff])
    G.append(coeff[0] + m*coeff[1] + m*(m-1)*coeff[2]/2)
D = S.Poly(4*(G[1]**2-4*G[0]*G[2]), m, q, domain=S.ZZ)
print("q=2 gamma:", [S.factor(v.subs(q, 2)) for v in G])
print("q=2 discriminant:", S.factor(D.as_expr().subs(q, 2)/4))

# Exact coefficient-positivity certificates, first in powers of m and
# then in binom(m,j). The latter also tests monotonicity on integers.
certified = False
for shift in (0, 2):
    E = S.Poly(D.as_expr().subs(q, q+shift), m)
    vals = [E.eval(i) for i in range(5)]
    differences = []
    while vals:
        differences.append(vals[0])
        vals = [b-a for a, b in zip(vals, vals[1:])]
    for name, coeffs in (("powers", [E.nth(i) for i in range(5)]),
                         ("binomial", differences)):
        pol = [S.Poly(v, q) for v in coeffs]
        minima = [min(p.coeffs(), default=0) for p in pol]
        print("q shift", shift, name, "min nonzero coefficients by m-degree:", minima)
        if min(minima) >= 0 and pol[0].eval(2-shift) > 0:
            certified = True
print("Strict positivity certified for all prime powers q and integers m>=0:", certified)

if not certified:
    fields = [n for n in range(2, 101) if len(S.factorint(n)) == 1]
    fields += [127, 256, 1024, 65537, 2**24, 2**48]
    for n in fields:
        p = S.Poly(D.as_expr().subs(q, n), m)
        intervals = p.intervals(eps=S.Rational(1, 8))
        candidates = {0}
        for (lo, hi), mult in intervals:
            for z in range(int(S.floor(lo))-1, int(S.ceiling(hi))+2):
                if z >= 0:
                    candidates.add(z)
        hits = sorted(z for z in candidates if p.eval(z) < 0)
        if hits:
            z = hits[0]
            print("COUNTEREXAMPLE q,m:", n, z, "isolated roots of 4*Delta:", intervals)
            print("gamma:", [v.subs({q:n, m:z}) for v in G], "Delta:", p.eval(z)/4)
            break
    else:
        print("Exact root isolation found no failing integer m for q =", fields)
```
