```python
from math import comb
from functools import lru_cache as memo
import numpy as np
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
# A[j]=sum F_aug([0,W]) over all rank j flats of full geometry.
# each nonzero flat of rank i lies in exactly G(r-i,j-i) flats for j>=2.
def pol(r,q,n,k):
    A=[(1,)]
    for j in range(1,k+1):
        m=1 if j<k else 0
        a=[0]*(j+m+1)
        for i in range(j):
            t=(n if j==1 else (G(r-i,j-i,q) if j<k else 1))*(-1)**(j-i+1)
            for l,v in enumerate(A[i]):
                a[l]+=t*v;a[l+j-i+m]-=t*v
        for i in range(1,len(a)):a[i]+=a[i-1]
        A.append(a[:-1])
    return A[-1]
def gam(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g
def check(g):
    if min(g)<=0:return True
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    import math
    scale=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    logs=[math.log(c)+i*scale for i,c in enumerate(g)]
    rr=np.roots([math.exp(v-max(logs)) for v in logs[::-1]])
    return max(abs(rr.imag))>1.e-7*max(1,max(abs(rr)))
n=0
for r in range(5,24):
    for q in [2,3,7,32,256,2**20]:
        N=G(r,1,q)
        n0=N-(q-1)**(r-1) # all independent coordinate hyperplanes.
        n1=(N*2+(q+1)-1)//(q+1) # double blocking lower bound
        for k in set([r,min(5,r),max(5,r-3)]):
            a=gam(pol(r,q,0,k));b=gam(pol(r,q,1,k));b=[v-w for v,w in zip(b,a)]
            for p in set([n1,n0,N,(n0+N)//2, min(N,n1*2),n0*3//4]):
                g=[v+w*p for v,w in zip(a,b)];n+=1
                if check(g):
                    print('possible',r,q,k,p,'compare',n1,n0,N,g)
                    raise SystemExit
print(n,'checked incl relaxed lower bound')
```
