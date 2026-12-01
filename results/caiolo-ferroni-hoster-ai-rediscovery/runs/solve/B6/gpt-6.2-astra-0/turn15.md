```python
from math import comb,log10,gcd
from functools import cache,reduce
from itertools import accumulate
import sympy as sp
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def calc(A,r,u):
    ds=[0]*(r+u+1)
    for k,row in enumerate(A):
        for i,v in enumerate(row):
            z=v*(-1)**(r-k+1);ds[i]+=z;ds[i+r-k+u]-=z
    return tuple(accumulate(ds[:-1]))
@cache
def P(n,r,q,u):
    if r==0:return (1,)
    return calc([[G(n,i,q)*v for v in P(i,i,q,1)] for i in range(r)],r,u)
def gam(h):
    a=list(h); d=len(h)-1; out=[]
    for i in range(d//2+1):
        v=a[i];out.append(v)
        for j in range(d-2*i+1):a[i+j]-=v*comb(d-2*i,j)
    assert not any(a)
    return out
r=9;n=54;m=18
x=sp.Symbol('x')
for q in (2,32,1048576):
    h=gam(P(n,r,q,0));den=G(m,r-1,q);mx=G(n,r-1,q)
    delta=gam([u-den*v for u,v in zip(P(m,r-1,q,1),P(r-1,r-1,q,1))])
    for name,mult in [('full',mx),('MRD',q**((n-m)*(r-1))*den)]+[(k,mx-mx//q**k) for k in range(7,18)]:
        g=[den*x+mult*y for x,y in zip(h,delta)]
        g=[v//reduce(gcd,g) for v in g]
        # exact sign at several scales, using adjacent coefficient ratios as guides
        # and supplement with exact Sturm if necessary
        from fractions import Fraction as Fr
        scales=[Fr(a,b) for a,b in zip(g,g[1:])]
        pts=sorted(set([Fr(0)]+[v*k for v in scales for k in (Fr(1,8),Fr(1,2),1,2,8)]))
        signs=[]
        for t in pts:
            s=sum(v*(-t.numerator)**i*t.denominator**(4-i) for i,v in enumerate(g))
            if s:signs.append(1 if s>0 else -1)
        changes=sum(a!=b for a,b in zip(signs,signs[1:]))
        if changes<4:
            p=sp.Poly.from_list(g[::-1],x)
            z=p.sqf_part()
            cnt=z.count_roots(-sp.oo,0)
            print('not isolated at coarse scales:',q,name,changes,'exact',cnt,z.degree(), flush=True)
        elif q==1048576:print(q,name,changes,[round(log10(t.numerator)-log10(t.denominator),2) for t in scales],flush=True)
```

