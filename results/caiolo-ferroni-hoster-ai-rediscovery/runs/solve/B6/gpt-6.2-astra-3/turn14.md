```python
from math import comb,log,exp
from functools import lru_cache as memo
import numpy as np,time,random
@memo(None)
def G(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)

# PG(k-1,Q) and PG(t+n-1,q) meeting along the q-subgeometry
# PG(t-1,q) inside a rank-t subspace of the former, for Q=q**e.
@memo(None)
def sub(k,t,s,l,Q,q):
    return G(t,l,q)*sum((-1)**v*q**comb(v,2)*G(t-l,v,q)*G(k-l-v,s-l-v,Q)
                       for v in range(min(s-l,t-l)+1))
def calc(n,t,k,Q,q,r,aug):
    if not r:return (1,)
    h=[0]*(r+aug+1)
    for s in range(min(k+1,r)):
        for l in range(min(s,t)+1):
            m=sub(k,t,s,l,Q,q)
            if not m:continue
            for j in range(min(n+1,r-s)):
                d=r-j-s
                c=(-1)**(d+1)*m*G(n,j,q)*q**((t-l)*j)
                for i,v in enumerate(F(j,l,s,Q,q)):
                    h[i]+=c*v;h[i+d+aug]-=c*v
    for i in range(1,len(h)):h[i]+=h[i-1]
    return tuple(h[:-1])
@memo(None)
def F(n,t,k,Q,q):return calc(n,t,k,Q,q,n+k,1)
def gam(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g
def test(g):
    if len(g)==3:return g[1]**2<4*g[0]*g[2],g[1]**2/(4*g[0]*g[2])-1
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    logs=[log(v)+s*i for i,v in enumerate(g)]
    rr=np.sort_complex(np.roots([exp(z-max(logs)) for z in logs[::-1]]))
    return max(abs(rr.imag)/(1e-49+abs(rr)))>1e-6,min(abs(rr[1:]/rr[:-1]-1))

def go():
    st=time.monotonic();cnt=0;best=(1e9,None);random.seed(411)
    for q,e in [(2,2),(4,3),(16,2),(2**12,2),(2,8),(2,40),(256,3),(256,8)]:
        Q=q**e
        for n,k in [(n,k) for k in range(2,12) for n in range(1,11) if n+k>=5]:
            for t in {k,max(1,k-1),k//2,1}:
                for r in {n+k,5,random.randint(5,n+k)}:
                    p=(n,t,k,Q,q,r);h=calc(*p,0);g=gam(h);cnt+=1
                    fail,gap=test(g)
                    if fail:
                        print('candidate',p,h,g,flush=True);return
                    if gap<best[0]:best=gap,p
            if time.monotonic()-st>170:
                print(cnt,best);return
        F.cache_clear();sub.cache_clear()
    print(cnt,best)
go()
```
