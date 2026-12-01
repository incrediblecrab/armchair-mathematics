```python
from pathlib import Path
src = r'''
from math import comb, prod
import numpy as np
from itertools import product
from functools import lru_cache

def gauss(n,k,q):
    if k<0 or k>n: return 0
    if q==1: return comb(n,k)
    return prod(q**i-1 for i in range(n-k+1,n+1))//prod(q**i-1 for i in range(1,k+1))
# poset types from bottom to top: (ranks, lower incidence rows, multiplicities)
def geom(r,q=1):
    return list(range(r+1)), [{k:gauss(j,k,q) for k in range(j+1)} for j in range(r+1)]
def affine(r,q):
    return list(range(r+1)), [{0:1, **{k:q**(j-k)*gauss(j-1,k-1,q) for k in range(1,j+1)}} for j in range(r+1)]
def trunc(P,r):
    a,z=P
    if r==a[-1]:return P
    ids=[i for i in range(len(a)) if a[i]<r]+[len(a)-1]
    ix={i:j for j,i in enumerate(ids)}
    return [a[i] for i in ids[:-1]]+[r],[{ix[k]:v for k,v in z[i].items() if k in ix} for i in ids]
def direct(P,Q):
    a,z=P;b,y=Q; n=len(b)
    return [i+j for i in a for j in b],[{k*n+l:u*v for k,u in row.items() for l,v in col.items()} for row in z for col in y]
def unif(r,n): return trunc(geom(n),r) if n<40 else (list(range(r+1)), [{k:comb(j,k) for k in range(j+1)} for j in range(r)]+[{k:comb(n,k) for k in range(r)}|{r:1}])
def tgeom(r,n,q):
    return list(range(r+1)),[{k:gauss(j,k,q) for k in range(j+1)} for j in range(r)]+[{k:gauss(n,k,q) for k in range(r)}|{r:1}]
def dual(P):
    a,z=P; n=len(a)
    out=[{} for _ in a]
    for i,row in enumerate(z):
        for j,v in row.items():out[n-1-j][n-1-i]=v*z[-1][i]//z[-1][j]
    return [a[-1]-v for v in reversed(a)],out
def mob(P):
    a,z=P; mu=[]
    for i,row in enumerate(z):
        w={}
        for j,c in row.items():
            if j!=i:
                for k,v in mu[j].items():w[k]=w.get(k,0)-c*v
        w[i]=1; mu.append(w)
    return mu
def chow(P):
    a,z=P; mu=mob(P); H=[]
    for i,(r,row) in enumerate(zip(a,mu)):
        f=[0]*max(r,1); f[0]=(-1)**r*row.get(0,0)
        for k,v in row.items():
            d=r-a[k]
            if d<2 or not v: continue
            v*=(-1)**d
            for j,b in enumerate(H[k]):
                c=v*b
                for l in range(1,d):f[j+l]+=c
        H.append(f)
    return H[-1]
def gamma(h):
    d=len(h)-1
    assert h==h[::-1]
    g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return g
def score(g):
    # discriminant test numerically after scaling
    while g and not g[-1]:g=g[:-1]
    if len(g)<3:return 0
    n=len(g)-1
    from math import log,exp
    l=(log(g[0])-log(g[-1]))/n
    rr=np.roots([exp(log(v)+l*i-log(g[0])) if v else 0 for i,v in reversed(list(enumerate(g)))])
    return max(abs(rr.imag)/(1e-100+abs(rr.real)))
def check(name,P):
    h=chow(P);g=gamma(h);s=score(g)
    if s>1e-5:
        print('HIT?',name,h,g,s,flush=True)
        return True
    return False
'''
Path('dualsearch.py').write_text(src)
from dualsearch import *
for r in (3,5,8,12):
    for n,q in [(r,2),(r+2,3),(r+8,17)]:
        check(('truncPG',r,n,q),tgeom(r,n,q))
    for q in (2,3,5,11,101):
        check(('affine',r,q),affine(r,q))
print('U34:',chow(unif(3,4)))
```

