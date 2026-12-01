```python
from math import comb, log, exp
from functools import lru_cache as cache
import numpy as np, time
@cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def accum(r,aug,ts):
    h=[0]*(r+aug+1)
    for k,f,m in ts:
        if (r-k)%2==0:m=-m
        for l,v in enumerate(f):
            h[l]+=m*v;h[l+r-k+aug]-=m*v
    for i in range(1,len(h)):h[i]+=h[i-1]
    return h[:-1]
@cache(None)
def F(i,j,q):
    if not i+j:return (1,)
    return accum(i+j,1,((a+b,F(a,b,q),Q(i,a,q)*comb(j,b))
                        for a in range(i+1) for b in range(j+1) if a+b<i+j))
def gam(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g
def get(r,R,q):
    return [gam(accum(r,0,((a+b,F(a,b,q),Q(R,a,q))
              for a in range(min(r-b,R+1))))) for b in range(r)]
def roots(g):
    k=len(g)-1
    s=(log(g[0])-log(g[-1]))/k
    logs=[log(v)+s*i for i,v in enumerate(g)]
    rr=np.sort_complex(np.roots([exp(z-max(logs)) for z in logs[::-1]]))
    return max(abs(rr.imag)/(1e-49+abs(rr))),min(abs(rr[1:]/rr[:-1]-1))
def go():
    st=time.monotonic();cnt=0;best=(1e9,None)
    for q in [32,4096,2**24,4]:
        for r in [5,6,7,8,9,10,12,14,16,18,20,24]:
            for R in [r,r+2,r-2,2*r]:
                mat=get(r,R,q)
                for e in range(max(1,R-r),R+1):
                    t=q**e
                    for a,b in [(1,16),(1,4),(1,2),(4,5),(1,1),(5,4),(2,1),(4,1),(16,1)]:
                        n=max(r,t*a//b)
                        g=[sum(v*comb(n,j) for j,v in enumerate(col)) for col in zip(*mat)]
                        im,gap=roots(g);cnt+=1
                        if im>1e-6:
                            print('candidate',r,R,q,n,g,flush=True)
                            return
                        if gap<best[0]:best=gap,(r,R,q,e,a,b)
                if time.monotonic()-st>170:
                    print(cnt,'closest',best);return
    print(cnt,'closest',best)
go()
```

