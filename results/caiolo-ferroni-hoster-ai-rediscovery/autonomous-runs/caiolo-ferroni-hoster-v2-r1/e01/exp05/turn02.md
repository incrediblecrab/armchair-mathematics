```python
from functools import cache
from math import comb, factorial
import sympy as sp

u, v = sp.symbols("u v")
def P(expr):
    return sp.Poly(expr, u, v, domain=sp.QQ)

zero, one = P(0), P(1)

def direct(fam):
    r = 6 if fam == "PG+free" else 7
    L = (r-1)//2
    kinds = fam.split("+")
    origins = {"PG":2, "free":0, "U":4}
    params = [P(z + origins[k]) for z,k in zip((u,v),kinds)]
    n0 = 6 if r == 6 else 4

    @cache
    def gaussian(axis,n,k):
        if k == 0 or k == n:
            return one
        return gaussian(axis,n-1,k-1) + params[axis]**k * gaussian(axis,n-1,k)

    @cache
    def choose_param(axis,k):
        ans = one
        for j in range(k):
            ans *= params[axis] - j
        return ans.mul_ground(sp.Rational(1,factorial(k)))

    @cache
    def down(axis,n,k):
        kind = kinds[axis]
        if n is None:  # Parent top in the free block has variable rank m.
            return choose_param(axis,k)
        if kind == "PG":
            return gaussian(axis,n,k)
        if kind == "U" and n == 4 and k < 4:
            return choose_param(axis,k)
        return P(comb(n,k))

    proper = [(i,k-i) for k in range(r) for i in range(k+1)
              if i <= n0 and (r == 6 or k-i <= 4)]
    parent = (n0,None if r == 6 else 4)
    F = {}
    # Z[B,A] counts type-A subflats of B. Aggregation with upper type as row
    # reverses convolution. Put T[B,A]=(-x)^d Z[B,A], S[B,A]=(-1)^d Z[B,A].
    # The dual kernel matrix is S*T^{-1}. Subtracting xI and dividing by
    # x-1 implements the reduced kernel, including its diagonal -1.
    # Hence H* = T * ((S-xT)/(1-x))^{-1}. Only low x powers are needed.
    for B in proper + [None]:
        if B == (0,0):
            F[B] = [one] + [zero]*L
            continue
        rank = r if B is None else sum(B)
        i,j = parent if B is None else B
        row = [zero]*(L+1)
        for (a,b), prev in F.items():
            d = rank-a-b
            if d <= 0 or a > i or (j is not None and b > j):
                continue
            weight = (-1)**(d+1)*down(0,i,a)*down(1,j,b)
            # Inverse bottom-column recurrence uses 1+...+x^d;
            # multiplication by T at the final top cancels the last power.
            cap = d - int(B is None)
            for k in range(L+1):
                row[k] += weight*sum(prev[max(0,k-cap):k+1], zero)
        if B is not None:
            F[B] = row
    g = []
    for k in range(L+1):
        g.append(row[k] - sum((comb(r-1-2*i,k-i)*g[i] for i in range(k)),zero))
    return g

expected = {
    "PG+free": ((32768,189376,124776), 19508629504, 213),
    "PG+PG": ((11264,325648,901448,181606), 38779528604081710088192, 625),
    "U+U": ((7,699,3986,1385), 4581335239633, 169),
}

for fam,(at0,D0,nterms) in expected.items():
    g = direct(fam)
    if len(g) == 3:
        a,b,c = g
        D = b*b-4*a*c
    else:
        d,c,b,a = g
        D = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    assert tuple(p.nth(0,0) for p in g) == at0
    assert D.nth(0,0) == D0 and len(D.terms()) == nterms and min(D.coeffs()) > 0
    print(fam, "disc common denominator",D.clear_denoms()[0],
          "disc positive monomials",len(D.terms()),"disc bidegree",D.degree_list(),
          "negative monomials per gamma coefficient",[sum(c<0 for c in []) for p in []]
          if not g else [sum(1 for c in p.coeffs() if c<0) for p in g], flush=True)
```
