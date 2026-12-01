```python
from math import comb
from fractions import Fraction
import sympy as sp

n, s = sp.symbols("n s")
def C(z, k):
    return sp.prod(z-i for i in range(k)) / sp.factorial(k)

def flags(r, z):
    out = []
    for mask in range(1 << (r-1)):
        sizes = [k for k in range(r-1, 0, -1) if mask & (1 << (k-1))]
        out.append(C(z, sizes[0]) * sp.prod(comb(a,b) for a,b in zip(sizes,sizes[1:]))
                   if sizes else sp.Integer(1))
    return out

def gamma(r, f):
    full = (1 << (r-1)) - 1
    g = [0,0,0]
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        T = full ^ S
        i = T
        while True:
            g[S.bit_count()] += (-1)**((T ^ i).bit_count()) * f[i]
            if i == 0:
                break
            i = (i-1) & T
    return tuple(map(sp.expand, g))

for r in (5,6):
    d = r-1
    f = flags(r,n)
    g = gamma(r,f)
    top = 1 << (d-1)
    small = flags(r,d)
    per_block = [f[i ^ top] - C(n,d)*small[i ^ top] if i & top else 0
                 for i in range(1 << d)]
    assert gamma(r,per_block) == tuple(-v for v in g)
    assert all(v.subs(n,d) == 0 for v in g)
    print("r =",r,"uniform gamma polynomials:",[sp.factor(v) for v in g])
    print("Q = -16 G(-1/4); test normalized forward differences at n=d+s")
    for label, p in zip(("a","b","c","Q"), (*g, 4*g[1]-16*g[0]-g[2])):
        R = sp.cancel(p/C(n,d))
        step = sp.factor(R.subs(n,n+1)-R)
        num, den = sp.fraction(sp.cancel(step.subs(n,d+s)))
        N,D = sp.Poly(num,s),sp.Poly(den,s)
        if D.LC() < 0:
            N,D = -N,-D
        print(label,"R(n) =",sp.factor(R),"; R(n+1)-R(n) =",step)
        print("  shifted numerator and denominator, ascending:",
              list(reversed(N.all_coeffs())), list(reversed(D.all_coeffs())),
              "strict positivity certificate:", all(c>=0 for c in N.all_coeffs()+D.all_coeffs())
              and N.nth(0)>0 and D.nth(0)>0)
```

