```python
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec
from itertools import combinations
import numpy as np

# Use v=y+z-x. Each pair below means normal.(x,y,v) <= RHS.
A = np.array([
    (-1,0,0),(0,-1,0),(0,0,-1),(1,0,0),(0,1,0),(0,0,1),
    (-1,0,0),(-1,-1,0),(-1,-1,0),(1,1,0),
    (-1,0,-1),(-1,0,-1),(1,0,1),(-1,1,-1),
    (0,1,-1),(0,-1,1),(-1,-1,-1),(-1,-1,1)
], dtype=np.int64)

ii,adj,den = [],[],[]
for inds in combinations(range(len(A)),3):
    i,j,k = inds
    cols = np.array([np.cross(A[j],A[k]),np.cross(A[k],A[i]),np.cross(A[i],A[j])]).T
    det = int(A[i] @ cols[:,0])
    if abs(det)>1:
        ii.append(inds)
        adj.append(cols if det>0 else -cols)
        den.append(abs(det))
ii,adj,den = np.array(ii),np.array(adj),np.array(den)
print("non-unimodular bases by determinant:", sorted(Counter(den.tolist()).items()))
print("exact solver availability:", [(n,find_spec(n) is not None,find_library(n))
                                      for n in ("islpy","isl","z3")],flush=True)

def rhs(P):
    a,b,h,r,s,t,u=P
    q,d,k=r-a-2*h,a+b+3*h-r,s-a
    return np.array([0,0,0,h,h,h,a-d,q-k,a-t,k,u-d,h-d,d,0,d-u,t-d,
                     h+u-2*d,a-d],dtype=np.int64)

def fractional_vertex(B):
    nums = (adj * B[ii][:,None,:]).sum(axis=2)
    mask = (nums % den[:,None] != 0).any(axis=1)
    ns,ds = nums[mask],den[mask]
    which = np.flatnonzero((ns @ A.T <= ds[:,None]*B).all(axis=1))
    if which.size:
        i = which[0]
        return tuple(ns[i].tolist()), int(ds[i])

def shapes(a,b,h):
    N=3*(a+b+2*h)
    for r in range(max(a,b)+2*h,min(N//2,a+b+3*h)+1):
        rem=N-2*r
        for s in range(max(a,b,(rem+2)//3),min(r,rem)+1):
            for t in range(min(s,rem-s),(rem-s+1)//2-1,-1):
                yield a,b,h,r,s,t,rem-s-t

# Precompute A times every integer point of the bounding cube.
cube = {}
for h in range(7):
    points=np.indices((h+1,)*3).reshape(3,-1)
    cube[h]=A @ points
hist,examples=Counter(),{}
for h in range(7):
    for b in range(8):
        for a in range(b+1):
            for P in shapes(a,b,h):
                B=rhs(P)
                f=int(((cube[h] <= B[:,None]).all(axis=0)).sum())
                fv=fractional_vertex(B)
                group=(min(f,4), fv is not None)
                hist[group]+=1
                if fv is not None and group not in examples:
                    examples[group]=(P,f,fv)
print("counts by (min(F(1),4), has fractional vertex):", sorted(hist.items()))
print("fractional examples as (parameters,F(1),(vertex numerator,denominator)):",examples)
```
