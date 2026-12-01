```python
from math import comb,log,exp
from functools import lru_cache as memo
import time, numpy as np
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def terms(n,a,k,q,r):
    for j in range(min(r,n)+1):
        m=G(n,j,q)
        for i in range(min(r-j,k)):
            yield i+j,pg(i+j,q),m*G(a,i,q)*q**((a-i)*j)
        if k+j<r:
            yield k+j,F(j,a,k,q),m
def calc(r,aug,ts):
    h=[0]*(r+aug+1)
    for d,f,m in ts:
        m*=(-1)**(r-d+1)
        for i,v in enumerate(f):
            h[i]+=m*v;h[i+r-d+aug]-=m*v
    for i in range(1,len(h)):h[i]+=h[i-1]
    return tuple(h[:-1])
@memo(None)
def pg(r,q):
    if not r:return (1,)
    return calc(r,1,((j,pg(j,q),G(r,j,q)) for j in range(r)))
@memo(None)
def F(n,a,k,q):
    return calc(n+k,1,terms(n,a,k,q,n+k))
def gam(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g
def check(g):
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=[log(v)+s*i for i,v in enumerate(g)]
    rr=np.roots([exp(v-max(z)) for v in z[::-1]])
    return max(abs(rr.imag))>1.e-7*max(1,max(abs(rr)))
def go():
    st=time.monotonic();cnt=0;best=(1e10,None)
    for q in [2,8,128,2**16]:
        for n in range(1,14):
            for k in range(1,13):
                if n+k<5:continue
                for a in [k+1,k+3,k+9,4*k]:
                    for r in sorted(set([5,n+k,max(5,n+k-2)])):
                        g=gam(calc(r,0,terms(n,a,k,q,r)));cnt+=1
                        if check(g):
                            print("possible",n,a,k,q,r,g);return
                        if len(g)==3:
                            ratio=g[1]**2/(g[2]*g[0])
                            if ratio<best[0]:best=ratio,(n,a,k,q,r)
        if time.monotonic()-st>200:break
    print(cnt,best)
go()
```
