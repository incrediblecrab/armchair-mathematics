```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
from itertools import permutations, combinations_with_replacement
from functools import lru_cache
from math import comb
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csr_matrix

@lru_cache(None)
def K(c,i,j):
    if min(i,j)<0 or i+j>sum(c): return (0,0)
    if not sum(c): return (1,0)
    h=next(k for k in range(3) if c[k])
    d=tuple(v-(k==h) for k,v in enumerate(c))
    def rot(z,k):
        a,b=z
        return ((a,b),(-b,a-b),(b-a,-a))[k%3]
    return tuple(map(sum,zip(K(d,i,j),rot(K(d,i-1,j),h),rot(K(d,i,j-1),2*h))))

def build(m):
    cs=[(m-i-j,i,j) for i in range(m+1) for j in range(m-i+1)]
    us=[(0,0,0),(0,0,1),(0,1,2)]
    cols=[(h,c) for h in range(3) for c in cs
          if (h!=0 or (c[1]<=c[2] and c[0]!=m))
          and (h!=2 or c[0]>=c[1]>=c[2])]
    G=np.array([h for h,c in cols])
    # Weighted number outside the largest affine fibre of the direction.
    dist=np.array([2*m+3-max(2*c[t]+us[h].count(t) for t in range(3)) for h,c in cols])
    M=[];base=[];bad=[];orbit=[];rows=[]
    for b in combinations_with_replacement(range(3),3):
        neg=tuple(sorted(-v%3 for v in b))
        for _,i,j in cs:
            if (sum(b)+i+2*j)%3 or (b,i,j)>(neg,j,i): continue
            wt=sum(v!=0 for v in b)+i+j
            if wt==0: continue
            forbidden=(wt<=3 or (2 not in b and sum(b)+i+2*j==21)
                       or (2 not in neg and sum(neg)+j+2*i==21))
            phases=[[sum(x*y for x,y in zip(b,p))%3 for p in permutations(u)] for u in us]
            row=[]
            for h,c in cols:
                A,B=K(c,i,j)
                tr=(2*A-B,-A-B,2*B-A)
                row.append(sum(tr[k] for k in phases[h]))
            M.append(row);base.append(6*comb(m,i)*comb(m-i,j))
            bad.append(forbidden);orbit.append(len(set(permutations(b))));rows.append((b,i,j))
    return cols,G,dist,np.array(M),np.array(base),np.array(bad),np.array(orbit),rows

for m,a in [(15,6),(16,7)]:
    cols,G,dist,M,B,bad,O,rows=build(m)
    p=3**(a-2); totals=np.array([(p-1)//2,3*p,p])
    E=(G==np.arange(3)[:,None]).astype(int)
    ix=np.r_[np.arange(len(B)),np.flatnonzero(bad)]
    sign=np.r_[-np.ones(len(B),int),np.ones(sum(bad),int)]
    print("m,a",m,a,"symmetrized columns/rows/forced zero",len(cols),len(rows),sum(bad),flush=True)
    for d in range(1,17):
        keep=np.where(dist>=d)[0]
        if len(set(G[keep]))<3: break
        A=np.c_[M[ix][:,keep]*(sign/B[ix])[:,None],-np.ones(len(ix))]
        res=linprog(np.r_[np.zeros(len(keep)),1.],A_ub=A,b_ub=-sign,
                    A_eq=np.c_[E[:,keep],np.zeros(3)],b_eq=totals,
                    bounds=(0,None),method="highs-ds")
        if not res.success: print(res.message); break
        if res.fun<1e-8: continue
        w=np.zeros(len(B),np.int64)
        np.add.at(w,ix,sign*np.rint(np.maximum(0,-res.ineqlin.marginals)*10**14/B[ix]).astype(np.int64))
        assert np.all(w[~bad]<=0)
        v=w.astype(object)@M[:,keep]
        const=int(w.astype(object)@B)
        mins=[int(min(v[G[keep]==h])) for h in range(3)]
        gap=const+sum(int(x)*y for x,y in zip(totals,mins))
        print("first excluded weighted minimum distance",d,"exact gap",gap,
              "constant",const,"group minima",mins,"multiplier support",np.count_nonzero(w),flush=True)
        if gap>0: break

    # Integer primal projective-direction orbit totals and integer dual counts
    # aggregated over singleton permutations; do not assume orbit averages are integers.
    keepD=np.where(~bad)[0]
    n=len(cols); t=len(keepD)
    L=np.zeros((len(B),n+t))
    L[:,:n]=M*O[:,None]
    L[keepD,n+np.arange(t)]=-6*3**a
    rhs=-B*O
    scale=np.maximum(1,np.max(np.abs(L),axis=1))
    C=LinearConstraint(csr_matrix(np.vstack((L/scale[:,None],np.c_[E,np.zeros((3,t))]))),
                       np.r_[rhs/scale,totals],np.r_[rhs/scale,totals])
    upper=np.r_[totals[G],np.full(t,3**(m+2-a))]
    res=milp(np.zeros(n+t),integrality=np.ones(n+t),bounds=Bounds(np.zeros(n+t),upper),
             constraints=C,options={"time_limit":45.0,"mip_rel_gap":0.0})
    print("integer feasibility:",res.message,flush=True)
    if res.x is not None:
        z=np.rint(res.x).astype(np.int64); x=z[:n]
        raw=(M.astype(object)@x+B)*O
        ok=(np.all(x>=0) and np.array_equal(E@x,totals) and
            np.all(raw[bad]==0) and np.all(raw>=0) and np.all(raw%(6*3**a)==0))
        print("exact aggregate table valid",ok,flush=True)
        if ok: print("nonzero primal orbit totals",[(cols[i],int(x[i])) for i in np.flatnonzero(x)],flush=True)
```
