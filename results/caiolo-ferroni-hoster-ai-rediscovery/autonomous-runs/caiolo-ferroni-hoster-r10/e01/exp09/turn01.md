```python
from functools import cache
from itertools import product
from math import comb
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring

Z, z = ring("z", sp.ZZ)
one = Z.one
t = sp.Symbol("t")

def engine(q, u, deleted=False):
    @cache
    def gauss(n, k, side):
        if k == 0 or k == n:
            return one
        v = (q, u)[side]
        return gauss(n-1, k-1, side) + v**k * gauss(n-1, k, side)

    @cache
    def lower(T, r):
        S,I,J = T
        out = []
        for s,i,j in product(range(S+1), range(I+1), range(J+1)):
            k = s+i+j
            if k >= r or (deleted and (s,i,j) == (1,0,0)):
                continue
            n = (gauss(S,s,0)*gauss(I,i,0)*gauss(J,j,1)
                 * q**((S-s)*i) * u**((S-s)*j))
            out.append(((s,i,j), r-k, n))
        return out

    # Gamma coefficients of 1+x+...+x^h in symmetric degree h.
    @cache
    def C(h):
        return tuple((-1)**j * comb(h-j,j) for j in range(h//2+1))

    def assemble(T, r, dual):
        out = [Z.zero for _ in range((r-dual)//2+1)]
        for V,d,n in lower(T,r):
            v = n if d%2 else -n
            for i,a in enumerate(F(V)):
                b = v*a
                for j,c in enumerate(C(d-dual)):
                    out[i+j] += c*b
        return tuple(out)

    @cache
    def F(T):
        return assemble(T,sum(T),0) if sum(T) else (one,)

    # Prop. 4.6; substitute its top term into Prop. 4.7 to obtain dual=1.
    return lambda T,r: assemble(T,r,1)

def disc(g):
    if len(g)==3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def check(label, H, cases):
    stats = Counter()
    for T,r in cases:
        g = H(T,r)
        D = disc(g)
        const = [int(a.get((0,),0)) for a in g]
        if T in ((2,2,2),(1,2,4),(1,3,3)) and sum(T)==r:
            print("sample",label,T,r,"gamma(variable field=2)",const,
                  "disc",int(D.get((0,),0)),flush=True)
        if D and min(D.values()) >= 0 and D.get((0,),0)>0:
            stats["positive by shifted coefficients"] += 1
            continue
        p = sp.Poly.from_dict(dict(D),t,domain=sp.ZZ)
        if p.is_zero:
            stats["identically zero"] += 1
            continue
        isol = p.intervals(inf=0,eps=sp.Rational(1,32))
        if not isol and p.eval(0)>0:
            stats["positive by isolation"] += 1
        else:
            stats["requires inspection"] += 1
            print("inspect",label,T,r,"isolating intervals in field minus 2",isol,
                  "value at 2",p.eval(0),flush=True)
    print(label,dict(stats),flush=True)

v = z+2
same = engine(v,v)
for r, ss in [(6,[2]), (7,[2,3,4])]:
    cases = [((s,i,j),r) for s in ss for i in range(1,6)
             for j in range(i,6) if s+i+j>=r]
    check("retained equal field rank "+str(r),same,cases)

for fixed in (2,4,8,16,64,256):
    check(("retained PG(2,q),PG(4,u), q fixed",fixed),engine(one*fixed,v),
          [((1,2,4),7)])
    check(("retained PG(2,q),PG(4,u), u fixed",fixed),engine(v,one*fixed),
          [((1,2,4),7)])
for fixed in (2,3,4,5,7,8,9,11,16,25,64,125):
    check(("deleted PG(3,q),PG(3,u), q fixed",fixed),engine(one*fixed,v,True),
          [((1,3,3),7)])
```
