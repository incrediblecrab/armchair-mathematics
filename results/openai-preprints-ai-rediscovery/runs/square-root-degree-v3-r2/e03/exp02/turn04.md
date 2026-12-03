```python
import numpy as np
from itertools import product, combinations_with_replacement
from math import comb, isqrt, lcm
from collections import Counter

# Each monotone table on the 3 x 4 x 5 grid is the epigraph of a
# coordinatewise nonincreasing 3 x 4 array with entries in {0,...,5}.
rows = [tuple(reversed(a)) for a in combinations_with_replacement(range(6),4)]
heights = []
for b in rows:
    top = [a for a in rows if all(x>=y for x,y in zip(a,b))]
    bot = [c for c in rows if all(x<=y for x,y in zip(c,b))]
    heights.extend((a,b,c) for a in top for c in bot)
assert len(heights)==116424
U = (np.arange(5) >= np.array(heights,dtype=np.int8)[...,None])
del heights
S = (2,3,4)
cells = list(product(*(range(s+1) for s in S)))
C = U.astype(np.int16)
# Finite differences give the common multilinear coefficient for any
# monomial using exactly i,j,k inputs in the respective blocks.
for ax,s in enumerate(S,1):
    V = np.moveaxis(C,ax,-1)
    for k in range(s):
        V[...,k+1:] = V[...,k+1:] - V[...,k:-1]
deg = np.zeros(len(C),dtype=np.int16)
rel = np.zeros((len(C),3),dtype=bool)
for ijk in cells:
    nz = C[(slice(None),)+ijk]!=0
    deg[nz] = np.maximum(deg[nz],sum(ijk))
    for j in range(3):
        if ijk[j]: rel[:,j] |= nz
nrel = rel @ np.array(S)
print("counts (actual degree, relevant inputs)",sorted(Counter(zip(deg.tolist(),nrel.tolist())).items()))
del C,V,rel
assert (deg<=nrel).all()

# For d = relevance the tangent bound follows by Bessel and concavity:
# L <= sqrt(d*q*(1-q)/(p*(1-p))). Check the remaining gates exactly.
idx = np.flatnonzero(deg<nrel)
F = U[idx].reshape(-1,60).astype(np.int32)
D = deg[idx]
del U
den = 1024
rn = np.array([isqrt(int(d)*den**2) for d in D],dtype=np.int64)
B9 = np.array([comb(9,k) for k in range(10)],dtype=np.int32)
b10 = [comb(10,k) for k in range(11)]
scale = np.array([lcm(*b10)//b for b in b10],dtype=np.int64)
wt = np.array([sum(c) for c in cells],dtype=np.int32)
outcomes = Counter()
first = {}
def check(A, ids, reflection, depth=0, left=0):
    ok = A.min(axis=1)>=0
    outcomes[("proved",depth)] += int(ok.sum())
    if ok.all(): return
    A,ids = A[~ok],ids[~ok]
    bad = np.minimum(A[:,0],A[:,-1])<0
    if bad.any():
        i=int(np.flatnonzero(bad)[0])
        key=("negative endpoint",int(D[ids[i]]))
        first.setdefault(key,(reflection,int(idx[ids[i]]),left,depth,
                              int(A[i,0]),int(A[i,-1])))
        outcomes["negative endpoint",depth]+=int(bad.sum())
    A,ids=A[~bad],ids[~bad]
    if not len(A): return
    if depth==3:
        outcomes["unresolved",depth]+=len(A)
        key=("unresolved",int(D[ids[0]]))
        first.setdefault(key,(reflection,int(idx[ids[0]]),left,depth))
        return
    P=np.empty_like(A); Q=np.empty_like(A)
    for i in range(11):
        P[:,i]=A[:,0]<<(10-i)
        Q[:,10-i]=A[:,-1]<<(10-i)
        A=A[:,:-1]+A[:,1:]
    check(P,ids,reflection,depth+1,left*2)
    check(Q,ids,reflection,depth+1,left*2+1)

allids=np.arange(len(F))
for refl in cells:
    # M[cell,k] = number of assignments with k ones whose reflected
    # positive block counts are cell. Signs are fixed within each block.
    M=np.zeros((60,10),dtype=np.int32)
    for abc in product(*(list(product(range(s-r+1),range(r+1))) for s,r in zip(S,refl))):
        cell=tuple(a+r-b for (a,b),r in zip(abc,refl))
        k=sum(a+b for a,b in abc)
        v=1
        for (a,b),s,r in zip(abc,S,refl): v*=comb(s-r,a)*comb(r,b)
        M[cells.index(cell),k]+=v
    assert np.array_equal(M.sum(axis=0),B9)
    Q=F@M
    W=F@(M*wt[:,None])
    r=sum(refl)
    # I[:,k] counts pivotal edges from weight k to weight k+1, in
    # absolute value. Monotonicity fixes each coordinate's edge sign.
    # At a vertex of reflected weight w, the sum of signs on its one
    # bits is w-r, and on its zero bits it is 9-r-w.
    I=W[:,1:]-r*Q[:,1:] - ((9-r)*Q[:,:-1]-W[:,:-1])
    assert (I>=0).all()
    # Degree-10 Bernstein coefficients of
    # rn*(p*(1-q)+(1-p)*q) - den*2*p*(1-p)*L,
    # normalized by the binomial coefficients up to one common factor.
    A=np.zeros((len(Q),11),dtype=np.int64)
    A[:,:-1]+=Q
    A[:,1:]+=B9[None,:]-Q
    A*=rn[:,None]
    A[:,1:-1]-=2*den*I
    A*=scale
    assert np.abs(A).max()<2**32  # three subdivisions fit in signed int64
    check(A,allids,refl)
print("signed deficient gate instances",len(F)*60)
print("Bernstein cell outcomes",sorted(outcomes.items()))
print("first failures by kind and degree",first)
```
