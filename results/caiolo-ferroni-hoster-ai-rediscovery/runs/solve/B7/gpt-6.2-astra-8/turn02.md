```python
from pathlib import Path
src = r'''
import math, itertools, functools, random
import numpy as np
from math import comb
from functools import lru_cache

# Types of flats; Z[y,x] counts subflats of type x in a flat of type y.
# W is the rank-signed inverse of Z.
def fromZ(ranks,Z):
    R=tuple(ranks)
    Z=np.array(Z,dtype=object)
    m=len(R)
    V=np.eye(m,dtype=object)
    for i in range(1,m):
        V[i,:i]=-Z[i,:i]@V[:i,:i]
    W=V*np.array([[(-1)**((i-j)%2) for j in R] for i in R],dtype=object)
    return R,Z,W

@lru_cache(None)
def gaussian(n,j,q):
    if j<0 or j>n: return 0
    if not j or j==n: return 1
    return gaussian(n-1,j-1,q)+q**j*gaussian(n-1,j,q)
def pg(r,q):
    return fromZ(range(r+1),[[gaussian(i,j,q) for j in range(r+1)] for i in range(r+1)])
def uniform(r,n):
    return fromZ(range(r+1),[[comb(n if i==r else i,j) if j<i else int(i==j) for j in range(r+1)] for i in range(r+1)])
def affine(r,q):
    return fromZ(range(r+1),[[1 if j==0 else (q**(i-j)*gaussian(i-1,j-1,q) if j<=i else 0) for j in range(r+1)] for i in range(r+1)])
def prod(A,B):
    r,Z,W=A
    s,Y,V=B
    return tuple(i+j for i in r for j in s), np.kron(Z,Y),np.kron(W,V)
def trunc(A,d):
    R,Z,W=A
    if d==R[-1]: return A
    I=[i for i,t in enumerate(R) if t<d]
    rr=tuple(R[i] for i in I)+(d,)
    ix=np.ix_(I,I)
    ZZ=Z[ix]; WW=W[ix]
    row=Z[-1,I]
    # mu(new top,lower), from previous rows of inverse zeta
    v=-(row*np.array([(-1)**((d-k)%2) for k in rr[:-1]],dtype=object))@WW
    def pad(M,v):
        b=np.zeros((len(rr),len(rr)),dtype=object)
        b[:-1,:-1]=M; b[-1,:-1]=v; b[-1,-1]=1
        return b
    return rr,pad(ZZ,row),pad(WW,v)

def hstar(A):
    R,Z,W=A
    H=[]
    for i,d in enumerate(R):
        h=[W[i,0]]+[0]*max(d-1,0)
        if d>=2:
            ag={}
            for j in range(i):
                t=R[j]; w=W[i,j]
                if w and t<=d-2:
                    if t not in ag: ag[t]=[0]*max(1,t)
                    for k,u in enumerate(H[j]): ag[t][k]+=u*w
            for t,p in ag.items():
                for j,u in enumerate(p):
                    for k in range(1,d-t): h[j+k]+=u
        H.append(h)
    return H[-1]
def gamma(h):
    d=len(h)-1
    return [h[0]] if d<=1 else _gamma(h,d)
def _gamma(h,d):
    a=h.copy(); g=[]
    for j in range(d//2+1):
        g.append(a[j])
        for k in range(j+1,d-j+1): a[k]-=g[-1]*comb(d-2*j,k-j)
    return g
def stats(g):
    if len(g)<3 or not g[-1]:return (1.,None)
    roots=np.roots([float(v/max(g)) for v in g[::-1]])
    if np.max(abs(roots.imag)/(1e-100+abs(roots.real)))>1e-7:return (-max(abs(roots.imag)/(1e-100+abs(roots.real))),roots)
    a=np.sort(-roots.real)
    return min(a[1:]/a[:-1]-1),roots
'''
Path('dual_search.py').write_text(src)
exec(src)
for A in [uniform(3,4),pg(7,3),affine(7,3),trunc(prod(pg(4,7),pg(5,13)),7)]:
    h=hstar(A); g=gamma(h); print(h,g,stats(g))
```

