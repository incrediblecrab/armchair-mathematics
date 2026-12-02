```python
from functools import cache
from itertools import product
import sympy as sp
from sympy.polys.rings import ring
from sympy import ZZ, QQ

def gamma(q, marked=None, ambient=None):
    @cache
    def G(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return G(n-1, k-1) + q**k * G(n-1, k)

    def wing(n, k, side):
        if marked is None:
            return G(n, k)
        return marked[side] if (n, k) == (2, 1) else 1

    limit = 2 if marked is not None else 5
    types = sorted((s for s in product(range(3), range(limit+1), range(limit+1))
                    if sum(s) <= 5 and not (marked is not None and s[0] and not any(s[1:]))),
                   key=sum)
    F = {}
    def accumulate(out, lower, count, d, length):
        # Props. 4.6-4.7: use 1+...+x^d for F, 1+...+x^(d-1) for H.
        w = (-1)**(d+1) * count
        for k in range(3):
            out[k] += w * sum(lower[k-j] for j in range(min(k, length)+1))

    for H,I,J in types:
        r = H+I+J
        v = [0,0,0] if r else [1,0,0]
        for (h,i,j), f in F.items():
            if h <= H and i <= I and j <= J and h+i+j < r:
                n = G(H,h)*q**((H-h)*(i+j))*wing(I,i,0)*wing(J,j,1)
                accumulate(v, f, n, r-h-i-j, r-h-i-j)
        F[H,I,J] = v

    v = [0,0,0]
    for (h,i,j), f in F.items():
        p = wing(2,i,0)*wing(2,j,1) if marked is not None else ambient[i]*ambient[j]
        n = G(2,h)*q**((2-h)*(i+j))*p
        d = 6-h-i-j
        accumulate(v, f, n, d, d-1)
    a = v[0]
    b = v[1]-5*a
    return a,b,v[2]-10*a-3*b

def disc(g):
    a,b,c = g
    return b*b-4*a*c

R,z = ring("z", ZZ)
q = z+2
g = gamma(q, (2,q+1))
D = disc(g)
print("MARKED slice (2,q+1), z=q-2")
print("gamma at q=2:", tuple(f.get((0,),0) for f in g))
print("Delta coefficients, ascending in z:", [D.get((i,),0) for i in range(D.degree()+1)])
print("real root isolation in z>=0:", sp.Poly(D.as_expr(), sp.Symbol("z")).intervals(inf=0))

R,z,u,v = ring("z,u,v", ZZ)
g = gamma(z+2, (u+2,v+2))
D = disc(g)
print("MARKED general q=2+z, counts 2+u,2+v:",
      "terms, negative terms, constant:", len(D), sum(c<0 for c in D.values()), D.get((0,0,0),0))
if any(c<0 for c in D.values()):
    print("negative coefficients:", [(e,c) for e,c in D.items() if c<0][:15])

R,s = ring("s", QQ)
for q in (2,3,4,5,7,8,9,11,13,16,19,23,25,27,32,49,64,101,1024):
    # t=q^m=q^2+s. Each [m choose k]_q is a polynomial in t.
    P = [R.one]
    for k in range(1,6):
        P.append(P[-1]*(q*q+s-q**(k-1))*QQ(1,q**(k-1)*(q**k-1)))
    g = gamma(q, ambient=P)
    D = disc(g)
    neg = sum(c<0 for c in D.values())
    print("FULL q",q,"deg",D.degree(),"negative shifted coeffs",neg,
          "gamma(m=2)" if q in (2,3) else "",
          tuple(f.get((0,),0) for f in g) if q in (2,3) else "")
    if neg:
        p = sp.Poly(D.as_expr(), sp.Symbol("s"))
        print("  roots s>=0:", p.intervals(inf=0,eps=sp.Rational(1,100)),
              "negative at exponents:", [m for m in range(2,31) if p.eval(q**m-q*q)<0])
```
