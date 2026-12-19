```python
from itertools import product
from math import comb
import sympy as sp
from sympy.polys.rings import ring

a,b,c,d,x,s,t = sp.symbols("a b c d x s t")
p15 = (b+x)/a
p06 = (x+d)/c
p35 = (1+b)/s
p03 = (a*p35+x)/b
p08 = (1+d)/t
p17 = (c+d*p15)/x
ptolemy = ((1+p06*p15)/x, (p03+p06*p35)/x, (1+p08*p17)/d)
proposed = ((a*c+(b+x)*(d+x))/(a*c*x),
            ((1+b)*(a*c+b*(d+x))+c*s*x)/(b*c*s*x),
            ((1+d)*(a*c+d*(b+x))+a*t*x)/(a*d*t*x))
assert all(sp.cancel(p-f) == 0 for p,f in zip(ptolemy,proposed))
print("Ptolemy residuals for p16,p36,p18: 0,0,0")

# Check an identity designed to explain why even the stronger Newton test passed.
# After extraction of y^h the right side is built from stable linear factors,
# coefficient extractions, and powers of nonvanishing monomials or (1+p),(1+q).
R,y,p,q,X = ring("y,p,q,X", sp.ZZ)
one = R.one

def direct(r,u,v):
    return ((one+y*(p+X)*(q+X))**r *
            ((one+p)*(one+y*p*(q+X)))**u *
            ((one+q)*(one+y*q*(p+X)))**v)

blocks = rows = 0
for r,u,v in product(range(4), repeat=3):
    N = direct(r,u,v)
    K = (one+y)**r*(one+p+y)**u*(one+q+y)**v
    for h in range(r+u+v+1):
        # On the left substitute b=X/p, d=X/q, clear powers of p,q,X.
        lhs = R.from_dict({(0,h+u-B,h+v-D,B+D+z-2*h): f
                           for (H,B,D,z),f in N.items() if H == h})
        assert all(min(key) >= 0 for key in lhs)
        Kh = R.from_dict({(0,P,Q,0): f for (H,P,Q,_),f in K.items() if H == h})
        rhs = (p+X)**u*(q+X)**v*Kh
        # Cross-multiply so verification uses integer polynomials only.
        assert (lhs*(one+p)**max(u-h,0)*(one+q)**max(v-h,0) ==
                rhs*(one+p)**max(h-u,0)*(one+q)**max(h-v,0))
        blocks += 1
        rows += len({(P,Q) for _,P,Q,_ in lhs})
print("Exact stable-product identity: verified (r,u,v,h) blocks, nonzero slices:", blocks, rows)

r,m,l,S,T,h,B,D = 4,4,3,1,1,4,4,4
u,v = m-S,l-T
g = r+u+v-h
scale = comb(m,S)*comb(l,T)
row = sorted((z+S+T-r-m-l, int(f)*scale)
             for (H,B0,D0,z),f in direct(r,u,v).items() if (H,B0,D0)==(h,B,D))
fixed = (g+T-r-l, B-m, g+S-r-m, D-l, S-m, T-l)
Z = sp.Symbol("Z")
poly = sp.Poly(sum(f*Z**(e-row[0][0]) for e,f in row), Z)
print("Example Laurent exponents (a,b,c,d,s,t):", fixed, "; (x exponent, coefficient):", row)
print("Shifted polynomial degree, distinct strictly negative roots (Sturm):",
      poly.degree(), poly.count_roots(-sp.oo,0))
```
