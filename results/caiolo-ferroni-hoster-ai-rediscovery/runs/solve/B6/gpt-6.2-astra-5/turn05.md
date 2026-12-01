```python
from math import comb, prod, log, exp
from functools import lru_cache
import numpy as np
@lru_cache(None)
def u(n):
    return [(-1)**j*comb(n-j,j) for j in range(n//2+1)]
def pmd(s):
    return [(j,{i:prod(s[j]-s[h] for h in range(i))//prod(s[i]-s[h] for h in range(i)) for i in range(j+1)}) for j in range(len(s))]
def pg(r,q):return pmd([(q**i-1)//(q-1) for i in range(r+1)])
def extend(A,n,r):
    # truncate A + n generic elements to r
    C=[];ix={}
    for i,(k,d) in enumerate(A):
        for j in range(min(n,r-k-1)+1):
            ix[i,j]=len(C)
            C.append((k+j,{ix[a,b]:v*comb(j,b) for a,v in d.items() for b in range(j+1)}))
    i=len(A)-1
    C.append((r,{ix[a,b]:v*comb(n,b) for a,v in A[i][1].items() for b in range(min(n,r-A[a][0]-1)+1)}))
    return C
def gamma(A):
    G=[]
    for i,(k,d) in enumerate(A):
        if i==0:G.append([1]);continue
        last=i==len(A)-1;g=[0]*((k-last)//2+1)
        for j,v in d.items():
            if j==i:continue
            t=k-A[j][0]
            for a,c in enumerate(G[j]):
                for b,w in enumerate(u(t-last)):g[a+b]+=(-1 if t%2==0 else 1)*v*w*c
        G.append(g)
    return G[-1]
def margin(g):
    h=(log(g[0])-log(g[-1]))/(len(g)-1)
    a=[log(c)+i*h for i,c in enumerate(g)]
    z=np.roots([exp(v-max(a)) for v in reversed(a)])
    if any(abs(v.imag)>1e-6*abs(v) for v in z):return -max(abs(v.imag)/abs(v) for v in z)
    b=sorted(abs(v) for v in z)
    return min((v-w)/(v+w) for w,v in zip(b,b[1:]))
best=(1,None)
for r in [5,6,7,9,11,15]:
    for q in [2,17,1009]:
        for s in [2,3,r//2,r-2,r]:
            A=pg(s,q)
            for i in range(0,2*s+3):
                n=max(r-s,round(q**(i/2)))
                g=gamma(extend(A,n,r)); b=margin(g)
                if b<best[0]:best=(b,(r,q,s,i))
                if b<0:print('candidate',best,g);raise SystemExit
print(best)
```

