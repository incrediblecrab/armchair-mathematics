```python
# Higgs lifts toward the free matroid (elongations) of projective geometries.
# Each flat either has old nullity < k (and is Boolean in the lift) or is
# an old flat with nullity >= k, whose restriction is again an elongation.
from functools import lru_cache
from math import comb, log, exp
import numpy as np
@lru_cache(None)
def Q(n,j,q):
    if j<0 or j>n: return 0
    if j in (0,n): return 1
    return Q(n-1,j-1,q)+q**j*Q(n-1,j,q)
def pts(j,q):return (q**j-1)//(q-1)
@lru_cache(None)
def spanning(j,s,q):
    n=pts(j,q)
    if s<j or s>n: return 0
    return comb(n,s)-sum(Q(j,i,q)*spanning(i,s,q) for i in range(j))
@lru_cache(None)
def boolean(j):
    f=np.array([1]* (1<<max(0,j-1)),dtype=object)
    for s in range(1,len(f)):
        a=s.bit_length();t=s^(1<<(a-1));b=t.bit_length()
        f[s]=f[t]*comb(j-b,a-b)
    return f
@lru_cache(None)
def flags(j,q,k,cap):
    out=np.zeros(1<<cap,dtype=object);out[0]=1
    for s in range(1,cap+1):
        m=sum(Q(j,i,q)*spanning(i,s,q) for i in range(max(0,s-k+1),min(s,j)+1))
        out[1<<(s-1):1<<s]=m*boolean(s)
        i=s-k
        if 0<i<j and pts(i,q)>=s:
            out[1<<(s-1):1<<s]+=Q(j,i,q)*flags(i,q,k,s-1)
    return out
def gamma(f,r):
    h=f.copy()
    for i in range(r-1):
        m=h.reshape((-1,2,1<<i));m[:,1,:]-=m[:,0,:]
    g=[0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s&(s>>1): g[s.bit_count()]+=h[len(f)-1-s]
    return g
def score(g):
    if len(g)==3:return g[1]**2/(4*g[0]*g[2])-1
    a=[exp(log(v)-log(g[0])+(log(g[0])-log(g[-1]))*i/(len(g)-1)) for i,v in enumerate(g)]
    z=sorted(np.roots(a[::-1]),key=lambda x:x.real)
    if any(abs(x.imag)>abs(x)*1e-7 for x in z):return -max(abs(x.imag/x) for x in z)
    return min(abs(x/y-1) for x,y in zip(z,z[1:]))
best={};n=0
for q in (2,3,7,32,257,2**20):
    for j in range(2,15):
        for k in range(0,8):
            R=min(pts(j,q),j+k)
            for r in range(5,min(R,13)+1):
                g=gamma(flags(j,q,k,r-1),r);n+=1
                sc=score(g)
                if r not in best or sc<best[r][0]:best[r]=(sc,(j,q,k))
                if sc<0:
                    print("candidate",r,j,q,k,g);raise SystemExit
print("elongated/truncated projective geometries",n,best)
```

