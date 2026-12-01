```python
from math import comb
from fractions import Fraction
from functools import lru_cache as memo
from itertools import product
import numpy as np
@memo(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    if not 0<=k<=n:return 0
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def G(H,r):
    g=[]
    for i in range((r-1)//2+1):g.append(H[i]-sum(x*comb(r-1-2*j,i-j) for j,x in enumerate(g)))
    return g
def test(g):
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g
        return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d<0
    z=np.roots([float(Fraction(v*g[0]**(i-1),g[1]**i)) if i else 1 for i,v in enumerate(g)][::-1])
    return max(abs(x.imag/x.real) for x in z)>1.e-6
def calc(q,dims,k,r,erase):
    # pages PG(k+d_i-1,q) with shared PG(k-1,q)
    dims=tuple(dims)
    types=[(i,u) for i in range(k+1) for u in product(*(range(d+1) for d in dims))
           if i+sum(u)<r and (not erase or sum(u)>0 or i==0)]
    types.sort(key=lambda t:t[0]+sum(t[1]))
    types.append((k,dims))
    ranks=[i+sum(u) for i,u in types[:-1]]+[r]
    Z=[];I=[];H=[]
    for h,(b,v) in enumerate(types):
        R=ranks[h]; lower=[]
        for a,(i,u) in enumerate(types[:h]):
            if i>b or any(x>y for x,y in zip(u,v)):continue
            val=Q(b,i,q)*q**((b-i)*sum(u))
            for x,y in zip(u,v):val*=Q(y,x,q)
            lower.append((a,val))
        inv={h:1}
        for a,val in lower:
            for l,w in I[a].items():inv[l]=inv.get(l,0)-val*w
        I.append(inv)
        p=[abs(inv.get(0,0))]+[0]*max(R-1,0)
        for l,w in inv.items():
            for t in range(1,R-ranks[l]):
                for i,x in enumerate(H[l]):p[t+i]+=abs(w)*x
        H.append(p)
    h=H[-1]
    assert h==h[::-1]
    return h,G(h,r)
def run():
    for r in range(5,16):
        for k in range(1,r):
            for dims in ((1,r-k),(2,r-k),(r-k,r-k),(1,1,r-k),(2,2,r-k),(3,3,3)):
                if k+sum(dims)<r:continue
                for q in (2,7,101):
                    for erase in (True,False):
                        h,g=calc(q,dims,k,r,erase)
                        if test(g):print('found',q,dims,k,r,erase,h,g);return
        print("done",r,flush=True)
run()
```
