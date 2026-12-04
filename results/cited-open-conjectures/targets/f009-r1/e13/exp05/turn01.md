```python
from itertools import combinations, product
from math import comb
from functools import lru_cache
import numpy as np

G = [tuple((a + s*i) % 5 for i in range(5))
     for s in (1, -1) for a in range(5)]

def generators(k, c, j):
    zero, one = (0,)*5, (1,)*5
    V = {zero+(-1,), one+(1,), zero+(0,), one+(0,)}
    for x, z in [((1,0,0,0,0), 0), ((1,0,1,0,0), 0),
                 ((c+k+1,c+k,c,c,c), j)]:
        V.update(tuple(x[i] for i in p)+(z,) for p in G)
    return np.array(sorted(V), dtype=np.int64)

def facets(V):
    # Every facet of this full-dimensional hull contains six affinely
    # independent generators. Compute all their homogeneous normals exactly.
    A = np.column_stack((V, np.ones(len(V), dtype=np.int64)))
    n = len(A)
    W = np.ones((1,1), dtype=np.int64)
    cols = [()]
    for r in range(1,7):
        old = {I:i for i,I in enumerate(cols)}
        cols = list(combinations(range(7),r))
        U = np.zeros((len(cols),comb(n,r)), dtype=np.int64)
        for h,I in enumerate(cols):
            terms = [(old[I[:b]+I[b+1:]], col, (-1)**(r-1+b))
                     for b,col in enumerate(I)]
            for i in range(r-1,n):
                count = comb(i,r-1)
                start = comb(i,r) if i >= r else 0
                dst = U[h,start:start+count]
                for src,col,sgn in terms:
                    a = int(A[i,col])*sgn
                    if a:
                        dst += a*W[src,:count]
        W = U
    normals = W[::-1].T * np.array([1,-1,1,-1,1,-1,1])
    out = set()
    for i in range(0,len(normals),4096):
        B = normals[i:i+4096]
        D = B @ A.T
        lo, hi = D.min(axis=1), D.max(axis=1)
        for B1 in (B[(hi==0)&(lo<0)], -B[(lo==0)&(hi>0)]):
            if len(B1):
                B1 = B1 // np.gcd.reduce(np.abs(B1),axis=1)[:,None]
                out.update(map(tuple,np.unique(B1,axis=0)))
    H = np.array(sorted(out),dtype=np.int64)
    assert len(H) and (H @ A.T <= 0).all()
    return H

@lru_cache(None)
def box_orbits(lo,hi):
    base = hi-lo+1
    X = np.indices((base,)*5,dtype=np.int64).reshape(5,-1).T
    weights = base**np.arange(4,-1,-1,dtype=np.int64)
    enc = X @ weights
    keep = np.ones(len(X),dtype=bool)
    stab = np.zeros(len(X),dtype=np.int64)
    for p in G:
        other = X[:,p] @ weights
        keep &= enc <= other
        stab += enc == other
    assert np.isin(stab[keep],[1,2,10]).all()
    return X[keep]+lo, 10//stab[keep]

def enumerate_dilate(V,H,m):
    X, sizes = box_orbits(int(m*V[:,:5].min()),int(m*V[:,:5].max()))
    orbits = np.zeros(11,dtype=np.int64)
    reps = []
    for i in range(0,len(X),512):
        B = X[i:i+512]
        D = B @ H[:,:5].T + m*H[:,6]
        for z in range(int(m*V[:,5].min()),int(m*V[:,5].max())+1):
            keep = (D <= -z*H[:,5]).all(axis=1)
            orbits += np.bincount(sizes[i:i+len(B)][keep],minlength=11)
            if keep.any():
                reps.extend(tuple(map(int,x))+(z,) for x in B[keep])
    a,u,v = map(int,orbits[[1,5,10]])
    # Traces on identity, a nonidentity rotation, and a reflection.
    return (a,u,v), (a+5*u+10*v,a,a+u), reps

hits = []
print("k c j | (#singleton,#five,#ten) in P ; in 2P | phi2(id,rot,refl) | sign",flush=True)
for k,c,j in product((1,2),(-1,0,1),(-1,0,1)):
    V = generators(k,c,j)
    H = facets(V)
    O1,N1,R1 = enumerate_dilate(V,H,1)
    O2,N2,R2 = enumerate_dilate(V,H,2)
    T = tuple(b-l*a+q for a,b,l,q in zip(N1,N2,(7,2,3),(21,1,1)))
    sign = O2[2]-2*O1[1]-7*O1[2]+2
    assert 10*sign == T[0]+4*T[1]-5*T[2]
    print(k,c,j,"|",O1,";",O2,"|",T,"|",sign,flush=True)
    if sign < 0:
        hits.append((k,c,j,sign))
print("Negative screens:",hits)
```
