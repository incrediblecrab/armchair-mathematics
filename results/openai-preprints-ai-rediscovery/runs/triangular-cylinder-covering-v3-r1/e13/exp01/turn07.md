```python
from itertools import combinations
from math import gcd
import numpy as np
from scipy.spatial import ConvexHull

# Test whether a whole edge acts as a certificate for the clusters in the
# warped strip search. This would replace many mesh exclusions by one theorem.
T=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],dtype=np.int64)
edge=(T[1]-T[0])//2
rng=np.random.default_rng(74481023)
D=48

def candidates(X):
    C=ConvexHull(X)
    tri=X[C.simplices]
    v=np.cross(tri[:,1]-tri[:,0],tri[:,2]-tri[:,0])
    g=np.gcd.reduce(abs(v),axis=1)
    v,g=v[g>0],g[g>0]
    v//=g[:,None]
    v*=np.sign(v[np.arange(len(v)),(v!=0).argmax(axis=1)])[:,None]
    N,inv=np.unique(v,axis=0,return_inverse=True)
    wt=np.zeros(len(N),dtype=np.int64); np.add.at(wt,inv,g)
    i,j=np.triu_indices(len(N),1)
    ds=np.vstack((edge,np.cross(N[i],N[j])))
    ds//=np.gcd.reduce(abs(ds),axis=1)[:,None]
    # Use Python integers to avoid overflow on nearly parallel directions.
    bb=(wt.astype(object) @ abs(N.astype(object) @ ds.astype(object).T)).tolist()
    tt=(4*D**2*abs(T.astype(object) @ ds.astype(object).T).sum(axis=0)).tolist()
    return ds,bb,tt

def gen(typ):
    if typ==0:
        # Completely arbitrary points, keeping a full bottom edge.
        k=rng.integers(3,14)
        return rng.multinomial(D,[.25]*4,size=k)
    if typ==1:
        # Arbitrary points near the two side faces containing the edge.
        k=rng.integers(3,14); B=[]
        for i in range(k):
            p=rng.dirichlet([.5]*4); p[rng.integers(2,4)]=0
            B.append(rng.multinomial(D,p/p.sum()))
        return np.array(B)
    if typ==2:
        # All rows connect to both endpoints of the bottom edge.
        B=[]
        for j in [0,1,2,3,4]:
            for i in [0,1]:
                h=4*int(rng.integers(1,D//4))
                p=[0,0,(4-j)*h//4,j*h//4]
                p[i]=D-h
                B.append(p)
        return np.array(B)
    if typ==3:
        # A single trapezoidal patch, with independent interface heights.
        B=[]
        for j in [0,4]:
            for i in [0,1]:
                h=int(rng.integers(1,D)); p=[0,0,(4-j)*h//4,j*h//4]
                p[i]=D-h; B.append(p)
        return np.array(B)
    # Rows with synchronized heights at both ends, but arbitrarily many knots.
    B=[]
    for j in range(7):
        h=6*int(rng.integers(1,D//6))
        for i in [0,1]:
            p=[0,0,(6-j)*h//6,j*h//6]; p[i]=D-h; B.append(p)
    return np.array(B)

for typ in range(5):
    worst=1; bad=0; eu_bad=0; example=None
    for _ in range(3200):
        B=gen(typ)
        V=np.vstack((D*T[:2],B @ T))
        if np.linalg.matrix_rank(V[1:]-V[0])<3: continue
        ds,b,t=candidates(V)
        best=min(range(len(b)),key=lambda i:b[i]/t[i])
        if b[best]*t[0]<b[0]*t[best]:
            bad+=1
            r=(b[best]*t[0])/(b[0]*t[best])
            if r<worst:
                worst=r
                example=(B.tolist(),list(map(int,ds[best])),(b[best],t[best]),(b[0],t[0]))
        if any(2*v*v<b[0]**2*sum(int(w)**2 for w in d) for v,d in zip(b,ds)): eu_bad+=1
    print("type",typ,"affine failures",bad,"Euclidean failures",eu_bad,
          "worst other/edge",worst,"witness",example,flush=True)
```
