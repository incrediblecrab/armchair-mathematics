```python
from pathlib import Path
src = r'''
import numpy as np
from itertools import permutations, combinations
from functools import lru_cache
from scipy.spatial import ConvexHull
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix

# In barycentric coordinates, each vertex is a row of four integers summing to L.
# The physical tetrahedron is regular in the induced R^4 metric.
def slabmesh(lower,upper,orders,L=48):
    # At t=0,1/2,1/2 use independent cuts along three parallel edges.
    # Neither the cuts nor the triangulations have to match across t=1/2.
    P=[]; cells=[]
    def idx(p):
        p=tuple(map(int,p))
        if p not in P: P.append(p)
        return P.index(p)
    for h,cuts in enumerate((lower,upper)):
        i,j,k,l=(0,1,2,3) if h==0 else (2,3,0,1)
        ends=[]
        for t,other in ((0,k),(L//2,k),(L//2,l)):
            a=np.zeros(4,dtype=int); a[i]=L-t; a[other]=t
            b=a.copy(); b[i]=0; b[j]=L-t
            ends.append((a,b))
        tris=[]
        for frac in [(0,0,0)]+list(cuts)+[(1,1,1)]:
            tris.append([idx(a+np.rint((b-a)*float(f)).astype(int))
                         for (a,b),f in zip(ends,frac)])
        for n,(a,b) in enumerate(zip(tris,tris[1:])):
            perm=orders[h][n]
            for s in range(3):
                cells.append(tuple([a[t] for t in perm[s:]]+[b[t] for t in perm[:s+1]]))
    return np.array(P),cells

def simplexprice(P,ids):
    X=P[ids,:3]
    H=ConvexHull(X)
    tri=X[H.simplices]
    n=np.cross(tri[:,1]-tri[:,0],tri[:,2]-tri[:,0])
    # Canonicalize unoriented primitive triangle normals, summing multiplicities.
    g=np.gcd.reduce(abs(n),axis=1); good=g>0
    q=n[good]//g[good,None]
    q*=np.sign(q[np.arange(len(q)),(q!=0).argmax(axis=1)])[:,None]
    N,inv=np.unique(q,axis=0,return_inverse=True)
    wt=np.zeros(len(N),dtype=np.int64); np.add.at(wt,inv,g[good])
    I,J=np.triu_indices(len(N),1)
    D=np.cross(N[I],N[J])
    D=D[np.any(D,axis=1)]
    D//=np.gcd.reduce(abs(D),axis=1)[:,None]
    d4=np.column_stack([D,-D.sum(axis=1)])
    bright=wt @ abs(N @ D.T)
    L=int(P[0].sum())
    aff=bright/(L**2*abs(d4).sum(axis=1))
    reg=bright/(L**2*np.sqrt(2*np.einsum('ij,ij->i',d4.astype(float),d4)))
    return aff.min(),reg.min(),ids[H.vertices]

def cellprices(P,C):
    cellbits=[sum(1<<int(i) for i in c) for c in C]
    pcache={}; sets=[0]*(1<<len(C)); out={}
    for m in range(1,len(sets)):
        bit=m&-m; s=sets[m^bit] | cellbits[bit.bit_length()-1]; sets[m]=s
        if s not in pcache:
            ids=np.array([i for i in range(len(P)) if s>>i&1])
            a,r,vs=simplexprice(P,ids)
            hk=sum(1<<int(i) for i in vs)
            pcache[s]=hk
            if hk not in out: out[hk]=[a,r,0]
        out[pcache[s]][2]|=m
    return list(out.values())

def solvecols(C,cols,j=0,omit=()):
    cl=[v for v in cols if v[2] not in omit]
    a=np.array([x[j] for x in cl]); masks=np.array([x[2] for x in cl])
    B=csc_matrix(((masks[None,:]>>np.arange(len(C))[:,None])&1))
    res=milp(a,integrality=np.ones(len(a)),bounds=Bounds(0,1),
             constraints=LinearConstraint(B,1,np.inf),options=dict(mip_rel_gap=0.0))
    return res.fun,[(cl[i][2],round(a[i],7)) for i in np.flatnonzero(res.x>.5)]

def checkvol(P,C):
    # The staircase sweeps out disjoint intervals on each fiber.
    # Check full-dimensionality and total determinant as a guard.
    v=np.array([abs(round(np.linalg.det(P[list(c[1:]),:3]-P[c[0],:3]))) for c in C])
    assert v.min()>0 and v.sum()==int(P[0].sum())**3
'''
Path('opposite_prism_search.py').write_text(src)
exec(src)
import time
from shutil import which
print("compiler",which("g++"))
rng=np.random.default_rng(41343)
for z in range(7):
    cuts=[[(.5,)*3] if z==0 else [tuple(rng.integers(1,8,3)/8)] for _ in range(2)]
    orders=[[rng.permutation(3) for _ in range(2)] for _ in range(2)]
    P,C=slabmesh(*cuts,orders,L=48); checkvol(P,C)
    tic=time.monotonic(); cl=cellprices(P,C)
    print(z,"P,C,columns",len(P),len(C),len(cl),"opt affine",solvecols(C,cl),
          "no half",solvecols(C,cl,omit=(63,4032)), "seconds",round(time.monotonic()-tic,2),flush=True)
```
