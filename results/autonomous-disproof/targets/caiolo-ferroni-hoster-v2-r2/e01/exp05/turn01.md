```python
from functools import cache
from itertools import product
from math import comb
import sympy as s
from sympy.polys.rings import ring

R, u, v = ring("u,v", s.ZZ)
q, Q = 2 + u, 2 + v
zero, one = R.zero, R.one

@cache
def gaussian(n, k, side):
    if k == 0 or k == n:
        return one
    z = (q, Q)[side]
    return gaussian(n-1, k-1, side) + z**k * gaussian(n-1, k, side)

# A = (zeta^rev)^sgn, B = zeta^sgn, so the dual kernel is A^{-1}B.
# Definition 2.4 gives H* = C^{-1}A, C = (B-xA)/(1-x).
# Store x-coefficients of the bottom row of C^{-1}, by upper flat type.
F = {}
H = {}
for t in sorted(product(range(2), range(4), range(4)), key=sum):
    e, a, b = t
    r = sum(t)
    h = [zero for _ in range(r+1)]
    f = [one if r == 0 else zero] + [zero for _ in range(r)]
    for w in product(range(e+1), range(a+1), range(b+1)):
        if w == t:
            continue
        i0, i, j = w
        d = r - sum(w)
        n = (gaussian(a, i, 0) * gaussian(b, j, 1)
             * q**((e-i0)*i) * Q**((e-i0)*j))
        for k, c in enumerate(F[w]):
            p = (-1)**d * n * c
            for z in range(k, k+d+1):
                f[z] -= p
            h[k+d] += p
    F[t] = f
    h = [c+p for c, p in zip(h, f)]
    if r:
        assert not h.pop() and h == h[::-1]
    H[t] = h

def at(p, a, b):
    return sum(int(c)*a**i*b**j for (i,j), c in p.items())

Y = s.Symbol("Q")
def fixed_q(p, q0):
    return s.Poly(sum(int(c)*(q0-2)**i*(Y-2)**j
                      for (i,j), c in p.items()), Y)

for t in [(1,2,3), (1,3,3)]:
    r = sum(t)
    n = r-1
    h = H[t]
    g = []
    for k in range(n//2+1):
        g.append(h[k] - sum(g[j]*comb(n-2*j, k-j) for j in range(k)))
    assert g[0] == q**(t[1]*(t[1]+1)//2)*Q**6
    for k in range(n+1):
        assert h[k] == sum(g[j]*comb(n-2*j,k-j)
                           for j in range(len(g)) if j <= k <= n-j)
    if len(g) == 3:
        a,b,c = g
        D = b*b-4*a*c
    else:
        a,b,c,d = g
        D = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

    print("\nrank", r)
    print("H*(x) at q=Q=2, ascending:", [at(p,0,0) for p in h])
    print("gamma at q=2, symbolic Q:", [s.factor(fixed_q(p,2).as_expr()) for p in g])
    print("D(2,2):", at(D,0,0))
    for label, p in [("leading gamma",g[-1]), ("discriminant",D)]:
        print(label, "after q=2+u,Q=2+v:",
              "bidegree", tuple(max(m[i] for m in p) for i in (0,1)),
              "terms", len(p), "negative coefficients", sum(c < 0 for c in p.values()),
              "least nonzero coefficient", min(p.values()), "constant", at(p,0,0))
        f2 = fixed_q(p,2)
        print(label, "q=2: number of real zeros on [2,infinity):",
              f2.count_roots(2,s.oo))
        if f2.count_roots(2,s.oo):
            print("isolating intervals:", f2.intervals(eps=s.Rational(1,1000), inf=2))
```
