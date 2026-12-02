```python
from functools import cache
from math import comb, factorial
import sympy as sp

def gamma(n, q):
    @cache
    def flags(contains_e0, k, mask):
        if not mask:
            return 1
        r = mask.bit_length()  # largest requested rank
        rest = mask ^ (1 << (r - 1))
        avoiding = comb(k, r) * flags(False, r, rest)
        if not contains_e0:
            return avoiding
        return q**r * avoiding + comb(k, r - 1) * flags(True, r - 1, rest)

    h = [flags(True, n, mask) for mask in range(32)]
    for bit in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    g = [0, 0, 0]
    for S in range(16):  # stable subsets of ranks 1,...,4; complement in 1,...,5
        if not (S & (S << 1)):
            g[S.bit_count()] += h[31 ^ S]
    return tuple(g)

grid = {(n,q): gamma(n,q) for n in range(5,11) for q in range(2,8)}
L = sp.Matrix([[comb(n,k) for k in range(6)] for n in range(5,11)]).inv()
R = sp.Matrix([[q**j for j in range(6)] for q in range(2,8)]).T.inv()
q, u, v = sp.symbols("q u v")
rows, shifted = [], []
for d in range(3):
    V = sp.Matrix([[grid[n,b][d] for b in range(2,8)] for n in range(5,11)])
    C = L * V * R
    row = [sp.factor(sum(C[k,j]*q**j for j in range(6))) for k in range(6)]
    rows.append(row)
    print("gamma", d, "coefficients of binom(n,k), k=0,...,5:", row)
    shifted.append(sp.Poly(sum(
        sp.prod(5+u-i for i in range(k))/factorial(k) * row[k].subs(q,2+v)
        for k in range(6)), u, v, domain=sp.QQ))

A,B,C = shifted
D = B*B - 4*A*C
for n,b in [(5,2),(10,7),(11,8),(37,19)]:
    g = gamma(n,b)
    assert g == tuple(P.as_expr().subs({u:n-5,v:b-2}) for P in shifted)
    print("(n,q), gamma, discriminant:", (n,b), g, g[1]**2-4*g[0]*g[2])

print("D in (u=n-5,v=q-2): bidegree, number of terms, least nonzero coefficient, constant:",
      D.degree_list(), len(D.terms()), min(D.coeffs()), D.nth(0,0))
for b in range(2,8):
    p = sp.Poly(D.as_expr().subs(v,b-2),u)
    print("q, exact number of D roots for n>=5:", b, p.count_roots(0,sp.oo))

# A common negative evaluation of G gives a shorter certificate than its discriminant.
for s in range(1,33):
    P = s*B - s*s*A - C  # -s^2 G(-1/s)
    if P.nth(0,0) > 0 and min(P.coeffs()) > 0:
        print("common separator s:", s)
        print("-s^2 G(-1/s), coefficients of binom(n,k):",
              [sp.factor(s*b-s*s*a-c) for a,b,c in zip(*rows)])
        print("shifted certificate: number of terms, minimum coefficient, constant:",
              len(P.terms()), min(P.coeffs()), P.nth(0,0))
        break
```
