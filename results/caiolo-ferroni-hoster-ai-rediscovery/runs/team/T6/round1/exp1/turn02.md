```python
import sympy as sp
from math import comb

m, u = sp.symbols("m u")
def choose(z, j):
    return sp.prod(z-i for i in range(j)) / sp.factorial(j)

def chains(z, ranks):
    p = sp.Integer(1)
    for j in reversed(ranks):
        p *= choose(z, j)
        z = j
    return p

def gamma(r, flags):
    beta = flags[:]
    for i in range(r-1):
        bit = 1 << i
        for mask in range(len(beta)):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    full = len(beta)-1
    return tuple(sp.expand(sum(beta[full ^ s] for s in range(1 << (r-2))
                               if not (s & (s >> 1)) and s.bit_count() == j))
                 for j in range(3))

for r in (5, 6):
    ranks = [tuple(i for i in range(1,r) if mask & (1 << (i-1)))
             for mask in range(1 << (r-1))]
    g = gamma(r, [chains(m, S) for S in ranks])
    change = gamma(r, [
        chains(m, S[:-1]) - choose(m,r-1)*chains(r-1,S[:-1])
        if r-1 in S else 0 for S in ranks])
    assert all(sp.expand(x+y) == 0 for x,y in zip(g, change))
    a,b,c = g
    # If L/C(m,r-1) increases, the hyperplane packing bound makes
    # Gamma_M(-1/4) negative for every n, not just the grid.
    L = 4*b - 16*a - c
    f = sp.cancel(L / choose(m,r-1))
    diff = sp.factor(f.subs(m,m+1) - f)
    num, den = sp.fraction(sp.cancel(diff.subs(m,u+r)))
    print("r =",r,"L(r) =", L.subs(m,r))
    print("L(m) =", sp.factor(L))
    print("f(m+1)-f(m) =", diff)
    print("at m=r+u: numerator =",sp.Poly(num,u).all_coeffs(),
          "denominator =", sp.factor(den))
    print("positive for u>=0 by coefficients:",
          all(v >= 0 for p in (num,den) for v in sp.Poly(p,u).all_coeffs())
          and num.subs(u,0)>0 and den.subs(u,0)>0)
```
