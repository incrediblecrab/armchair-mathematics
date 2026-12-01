```python
# Principal truncations inside a projective geometry. Contract a generic
# c-dimensional subspace inside a distinguished a-dimensional subspace U,
# over an extension field, so U has residual rank t=a-c.
from functools import lru_cache
from math import log,exp
import numpy as np
@lru_cache(None)
def Q(n,k,q):
    if k in (0,n):return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
@lru_cache(None)
def PG(r,q):
    f=np.zeros(1<<max(0,r-1),dtype=object);f[0]=1
    for j in range(1,r):
        f[1<<(j-1):1<<j]=Q(r,j,q)*PG(j,q)
    return f
@lru_cache(None)
def flags(a,b,t,q,cap):
    # Flat not containing U: old PG flat with intersection i<t.
    # Otherwise its interval is the same construction with smaller b.
    out=np.zeros(1<<cap,dtype=object);out[0]=1
    for d in range(1,cap+1):
        m=sum(Q(a,i,q)*Q(b,d-i,q)*q**((a-i)*(d-i)) for i in range(max(0,d-b),min(t-1,d)+1))
        out[1<<(d-1):1<<d]=m*PG(d,q)
        if 0<=d-t<=b:
            out[1<<(d-1):1<<d]+=Q(b,d-t,q)*flags(a,d-t,t,q,d-1)
    return out
def gamma(f,r):
    h=f.copy()
    for i in range(r-1):
        m=h.reshape((-1,2,1<<i));m[:,1,:]-=m[:,0,:]
    g=[0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s&(s>>1):g[s.bit_count()]+=h[-1-s]
    return g
def score(g):
    if len(g)==3:return g[1]**2/(4*g[0]*g[2])-1
    a=[exp(log(v)-log(g[0])+(log(g[0])-log(g[-1]))*i/(len(g)-1)) for i,v in enumerate(g)]
    z=sorted(np.roots(a[::-1]),key=lambda x:x.real)
    if any(abs(x.imag)>abs(x)*1e-7 for x in z):return -max(abs(x.imag/x) for x in z)
    return min(abs(x/y-1) for x,y in zip(z,z[1:]))
best={};n=0
for q in (2,8,257,2**20):
    for t in range(1,9):
        for a in [t+1,t+2,t+6,t+13]:
            for b in range(1,13):
                R=t+b
                if R<5:continue
                f=flags(a,b,t,q,min(12,R-1))
                for r in range(max(5,min(R-4,10)),min(13,R)+1):
                    g=gamma(f[:1<<(r-1)],r);sc=score(g);n+=1
                    if r not in best or sc<best[r][0]:best[r]=(sc,(q,a,b,t))
                    if sc<0:
                        print("candidate",r,q,a,b,t,g,flush=True);raise SystemExit
    flags.cache_clear()
print("principal truncations and global truncations",n,best)
```
