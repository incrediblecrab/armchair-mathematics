```python
import os
for k in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
from itertools import product, permutations, combinations
from fractions import Fraction as F
from math import floor
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

V=np.array([(-24,0,0),(24,0,0),(0,-24,24),(0,24,24),(11,0,16),(0,11,8)],int)
# All 13 primitive cube directions modulo sign. Chart rows have cross product +/-d.
D=np.array([v for v in product((-1,0,1),repeat=3) if any(v) and next(i for i in v if i)==1])
charts=[]
for d in D:
    i=np.flatnonzero(d)[0]
    charts.append([np.eye(3,dtype=int)[j]-d[j]*np.eye(3,dtype=int)[i] for j in range(3) if j!=i])
charts=np.array(charts)
assert all(np.all(abs(np.cross(*q))==abs(d)) for q,d in zip(charts,D))
def hull(P):
    P=sorted(set(P))
    def half(S):
        Q=[]
        for p in S:
            while len(Q)>=2:
                a,b=Q[-2:]
                if (b[0]-a[0])*(p[1]-a[1])>(b[1]-a[1])*(p[0]-a[0]): break
                Q.pop()
            Q.append(p)
        return Q
    return half(P)[:-1]+half(reversed(P))[:-1]
def area(P):
    return F(abs(sum(a[0]*b[1]-a[1]*b[0] for a,b in zip(P,P[1:]+P[:1]))),2*24**2)
def clip(P,k,h,sgn):
    R=[]
    for a,b in zip(P,P[1:]+P[:1]):
        A=sgn*(a[k]-h); B=sgn*(b[k]-h)
        if A>=0: R.append(a)
        if A*B<0: R.append(tuple(F(u)+F(A,A-B)*(v-u) for u,v in zip(a,b)))
    return R
sh=[hull([tuple(map(int,p)) for p in V@q.T]) for q in charts]
brightness=list(map(area,sh))

# Test actual interior witness points, not whole outer voxels; enough for lower bounds.
origins=np.array(list(product(range(-8,8),range(-8,8),range(8))))
off=np.array(sorted({tuple(4+np.array(p)*s) for p in permutations((1,2,3))
                     for s in map(np.array, product((-1,1),repeat=3))}))
X=(8*origins[:,None,:]+off[None,:,:]).reshape(-1,3) # physical coordinates X/64
for a,b,c in combinations(V,3):
    n=np.cross(b-a,c-a)
    t=(V-a)@n
    if np.any(n) and (min(t)==0 or max(t)==0):
        if max(t)>0: n=-n
        X=X[3*(X@n)<8*(a@n)]
assert len(X)>0
cost=[]; weights=[]; cid=[]; rows=[]
for j,q in enumerate(charts):
    pix,idx=np.unique((X@q.T)//8,axis=0,return_inverse=True)
    rows.append(idx+len(cost))
    for i,k in pix.tolist():
        P=sh[j]
        for s,h,sgn in [(0,3*i,1),(0,3*i+3,-1),(1,3*k,1),(1,3*k+3,-1)]:
            P=clip(P,s,h,sgn)
        v=area(P)
        assert v>0
        cost.append(v); weights.append(v/brightness[j]); cid.append(j)
R=np.array(rows).T
print("directions/brightness:",list(zip(D.tolist(),map(str,brightness))),flush=True)
print("interior witnesses, tracked columns:",len(R),len(cost),flush=True)

# Exact dual certificate for restrictions of the sampled hypergraph.
def solve(use,limit):
    use=np.array(use); sel=np.flatnonzero(np.isin(cid,use))
    r=np.searchsorted(sel,np.unique(R[:,use],axis=0))
    n,k=r.shape
    rng=np.random.default_rng(42)
    ids=rng.permutation(n)[:min(limit,n)]
    w=[weights[i] for i in sel]
    for loop in range(3):
        rr=r[ids]; a=csr_matrix((-np.ones(rr.size),rr.ravel(),np.arange(len(rr)+1)*k),
                                 shape=(len(rr),len(w)))
        lp=linprog(np.array(w,float),A_ub=a,b_ub=-np.ones(len(rr)),bounds=(0,None),method="highs",
                   options={"time_limit":35.})
        if not lp.success:
            print("LP stopped",lp.message,flush=True); break
        Y=np.maximum(0,np.floor(-lp.ineqlin.marginals*10**10).astype(np.int64))
        load=np.zeros(len(w),np.int64)
        np.add.at(load,rr.ravel(),np.repeat(Y,k))
        scale=min([F(1)]+[v*10**10/int(t) for v,t in zip(w,load) if t])
        lb=scale*F(int(Y.sum()),10**10)
        miss=np.flatnonzero(lp.x[r].sum(axis=1)<1-1e-8)
        bad=np.sum((lp.x>1e-7)&(lp.x<1-1e-7))
        print("axes/rows/lower bound/remaining/fractional:",len(use),len(ids),lb,len(miss),bad,flush=True)
        if lb>=F(1,2) or not len(miss): break
        ids=np.unique(np.r_[ids,rng.permutation(miss)[:limit]])
solve(np.flatnonzero((D==0).any(1)),1300)
solve(range(len(D)),2300)
```
