```python
from math import comb,log,exp
from functools import lru_cache
import numpy as np
@lru_cache(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def pg(r,q,t):
    return [(j,[ga(j if j<t else r,i,q) if i<j else 1 for i in range(j+1)]) for j in range(t+1)]
@lru_cache(None)
def u(n):return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
def gamma(A,l,q,r):
    s=len(A)-1;G={}
    for i,(k,d) in enumerate(A):
        for j in range(l+1):
            last=(i,j)==(s,l)
            if k+j>=r and not last:continue
            n=r if last else k+j
            if n==0:G[i,j]=[1];continue
            g=[0]*((n-last)//2+1)
            for a,v in enumerate(d):
                for b in range(j+1):
                    if (a,b) not in G:continue
                    delta=n-A[a][0]-b;w=v*ga(j,b,q)*q**((j-b)*A[a][0])*(1 if delta%2 else -1)
                    for e,z in enumerate(u(delta-last)):
                        w1=w*z
                        for f,y in enumerate(G[a,b]):g[e+f]+=w1*y
            G[i,j]=g
    return G[s,l]
def margin(g):
    h=(log(g[0])-log(g[-1]))/(len(g)-1)
    a=[log(c)+i*h for i,c in enumerate(g)]
    z=np.roots([exp(v-max(a)) for v in reversed(a)])
    if any(abs(v.imag)>1e-6*abs(v) for v in z):return -max(abs(v.imag)/abs(v) for v in z)
    b=sorted(abs(v) for v in z)
    return min((v-w)/(v+w) for w,v in zip(b,b[1:]))
best=(1,None);bad=[]
for s,k,l,r in [(8,5,5,9),(6,3,3,5),(6,4,4,7),(8,5,5,10),(10,5,4,9),(10,5,6,9),(5,5,5,9),(5,3,4,7),(5,3,3,5),(7,4,4,7),(4,2,4,5),(4,2,3,5)]:
 for p in [2,8,64,1024,65536]:
    for q in sorted({2,8,64,256,p,p*p,p**s}):
        g=gamma(pg(s,p,k),l,q,r);b=margin(g)
        if b<best[0]:best=b,(s,k,l,r,p,q)
        if b<0:bad.append((b,(s,k,l,r,p,q)))
print('best',best,'negative',sorted(bad)[:15])
```

