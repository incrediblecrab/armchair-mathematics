```python
from math import comb, log, exp
from fractions import Fraction
from functools import lru_cache as memo
import numpy as np
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@memo(None)
def calc(n,q,r,a):
    if r==0:return (1,)
    out=[0]*(r+a+1)
    for j in range(r):
        m=G(n,j,q)*(-1)**(r-j+1)
        for i,v in enumerate(calc(j,q,j,1)):
            out[i]+=m*v;out[i+r-j+a]-=m*v
    for i in range(1,len(out)):out[i]+=out[i-1]
    return tuple(out[:-1])
def gam(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g
def check(g):
    if min(g)<=0:return True
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=[log(v)+s*i for i,v in enumerate(g)]
    rr=np.roots([exp(v-max(z)) for v in z[::-1]])
    return max(abs(rr.imag))>1.e-7*max(1,max(abs(rr)))
count=0;best=(1e10,None)
for r in range(5,21):
    for q in [1,2,4,16,256,2**18]:
        for n in [r+1,r+5,2*r+5,3*r]:
            a=gam(calc(n,q,r,0)); h=calc(r-1,q,r-1,1);N=G(n,r-1,q)
            for b in sorted({r,n-1,(n+r)//2}):
                m=G(b,r-1,q); hb=calc(b,q,r-1,1)
                v=gam([u-m*w for u,w in zip(hb,h)])
                if b*2-n>r-2:lim=1
                else:lim=N//m
                for c in set([1,lim,lim//2,lim//q,max(0,lim-lim//max(q,2)),N//m]):
                    g=[u+c*w for u,w in zip(a,v)];count+=1
                    if check(g):
                        print("possible",r,n,q,b,c,"lim",lim,"g",g,flush=True)
                        raise SystemExit
                    if len(g)==3:
                        ratio=g[1]**2/(g[2]*g[0])
                        if ratio<best[0]:best=ratio,(r,n,q,b,c)
print("checked",count,"best",best)
```
