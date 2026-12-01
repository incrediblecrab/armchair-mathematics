```python
from math import comb, log, exp
from functools import lru_cache
import numpy as np
from itertools import product
@lru_cache(None)
def G(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
# Flat types and their subflat multiplicities
def pg(n,q):
    return [(i,[G(i,j,q) for j in range(i+1)]) for i in range(n+1)]
def uni(n,r):
    return [(i,[comb(i if i<r or j==i else n,j) for j in range(i+1)]) for i in range(r+1)]
def aff(n,q):
    return [(i,[1]+[G(i-1,j-1,q)*q**(i-j) for j in range(1,i+1)]) for i in range(n+1)]
def prodtr(P,Q,r):
    ids=sorted((P[i][0]+Q[j][0],i,j) for i in range(len(P)) for j in range(len(Q)) if P[i][0]+Q[j][0]<r)
    ids.append((r,len(P)-1,len(Q)-1))
    return [(d,[P[i][1][k]*Q[j][1][l] if k<=i and l<=j else 0 for _,k,l in ids[:s+1]]) for s,(d,i,j) in enumerate(ids)]
def calc(P):
    deg=P[-1][0]; m=(deg-1)//2
    fs=[];rr=[]
    for d,z in P:
        rr.append(d)
        f=[int(d==0)]+[0]*m
        for j,c in enumerate(z[:-1]):
            if not c:continue
            g=d-rr[j]; s=c if g%2 else -c; old=fs[j]
            su=0
            for k in range(m+1):
                su+=old[k]-(old[k-g-1] if k>g else 0)
                f[k]+=s*su
        fs.append(f)
    h=f[:]
    for j,c in enumerate(P[-1][1][:-1]):
        g=deg-rr[j]
        for k in range(g,m+1):h[k]+=(-1)**g*c*fs[j][k-g]
    gam=[]
    for i,hi in enumerate(h):gam.append(hi-sum(a*comb(deg-1-2*j,i-j) for j,a in enumerate(gam)))
    return gam
def score(g):
    if len(g)==3:return (4*g[0]*g[2]-g[1]**2)/g[1]**2
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    roots=np.roots([exp(log(a)-log(g[0])+i*z) for i,a in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots):return max(abs(x.imag/x) for x in roots)
    roots=sorted(roots.real)
    return -min(1-y/x for x,y in zip(roots,roots[1:]))
print('uniform',calc(uni(6,5)))
for r in (5,6,7,9,12):
    best=(-2,)
    for d in (r//2,r-2,r-1,r):
        for q in (2,7,101):
            P=pg(d,q)
            for Q,name in [(uni(n,min(r,n)),('U',n)) for n in (r,30,300,30000,q**(d-1),q**(d//2)) if n>=1]+[(pg(r,s),('PG',s)) for s in (2,7,q)]+[(aff(r,q),('AG',q))]:
                if d+Q[-1][0]<r:continue
                g=calc(prodtr(P,Q,r)); b=(score(g),d,q,name)
                if b>best:best=b
    print(r,best)
```

