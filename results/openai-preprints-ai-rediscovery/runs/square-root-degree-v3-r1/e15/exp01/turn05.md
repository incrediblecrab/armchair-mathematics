```python
import numpy as np
from itertools import product
from fractions import Fraction
from scipy.sparse import coo_matrix, vstack, csr_matrix
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from math import isqrt

# One coefficient per cyclic orbit of actual signed products. Each template
# includes all 128 sign choices. Pin i is (i,-1); (i,j) is a pair factor.
# Rotate the seven seed coordinates and seven spare coordinates together.
n,d=15,7
N=1<<n
def rot(i,r):
    return i if i in (-1,14) else 7*(i//7)+(i%7+r)%7
def shift(x):
    return (x&16384)|((x<<1)&126)|((x>>6)&1)|((x<<1)&16128)|((x>>6)&128)
seen=set(); reps=[]; weights=[]
for x in range(N):
    if x in seen: continue
    orbit={x}; y=shift(x)
    while y!=x:
        orbit.add(y); y=shift(y)
    seen.update(orbit); reps.append(x); weights.append(len(orbit))
assert sum(weights)==N
X=np.array(reps)
row=np.arange(len(X))
seed=np.array([1 if (x&127).bit_count()<4 else -1 for x in reps])
g=np.array([w*(16-2*x.bit_count()) for x,w in zip(reps,weights)])
g0=int(g@seed)
assert Fraction(g0,N)==Fraction(35,16)
target=(1<<(n-d+1))*(((N+isqrt(d*N*N))//2)//(1<<(n-d+1))+1)
targetDelta=target-(N+g0)//2

def pins(seq):
    return [(i,-1) for i in seq]
templates=[
    pins(range(7)), pins(range(7,14)),
    pins([0,2,4,7,9,11,14]), pins([0,1,7,8,10,12,14]),
    pins([0,3,7,9,10,11,12]), pins([1,4,6,8,9,12,13]),
    pins([0,1,8,10,12,14])+[(4,13)],
    pins([1,3,7,11,14])+[(4,9),(6,12)],
    pins([0,8,10,14])+[(2,11),(4,13),(6,9)],
    pins([1,7,14])+[(0,10),(3,12),(4,11),(6,9)],
    pins([9,14])+[(0,10),(1,12),(2,8),(3,11),(6,13)],
    pins([14])+[(i,7+(2*i+1)%7) for i in range(6)],
    [(i,7+(3*i)%7) for i in range(7)],
]
cols={}; shapes=set(); rr=[]; cc=[]; vv=[]
def add_template(t):
    assert len(set(i for pair in t for i in pair if i>=0))==sum(1+(j>=0) for i,j in t)
    for r in range(7):
        shape=tuple(sorted((rot(i,r),rot(j,r)) for i,j in t))
        if shape in shapes: continue
        shapes.add(shape)
        # sign choice 0 selects + pin / + pair. On its support a
        # pair factor has value x_i, independently of its sign choice.
        word=np.zeros(len(X),dtype=int); phase=np.ones(len(X),dtype=int)
        for k,(i,j) in enumerate(shape):
            a=(X>>i)&1
            if j<0: b=a
            else:
                b=a^((X>>j)&1)
                phase*=1-2*a
            word+=b<<k
        lut=[]
        for w in range(128):
            label=min(tuple(sorted((rot(i,h),rot(j,h),(w>>k)&1)
                                   for k,(i,j) in enumerate(shape))) for h in range(7))
            if label not in cols: cols[label]=len(cols)
            lut.append(cols[label])
        rr.append(row); cc.append(np.array(lut)[word]); vv.append(phase)

rng=np.random.default_rng(128371)
for it,t in enumerate(templates,1):
    add_template(t)
    if it not in (4,8,13): continue
    U=coo_matrix((np.concatenate(vv),(np.concatenate(rr),np.concatenate(cc))),
                 shape=(len(X),len(cols))).tocsr()
    U.eliminate_zeros()
    p=np.asarray(U.T@g).ravel()
    lo=(-1-seed)//2; hi=(1-seed)//2
    print("templates",it,"signed orbit coefficients",len(p),
          "rows",len(X),"nonzeros",U.nnz,flush=True)
    # Lazy truth rows. An approximate dual on even a SUBSET of the rows
    # gives an exact upper certificate after integer rounding and charging
    # its residual against |c_j|<=1.
    active=rng.choice(len(X),min(800,len(X)),replace=False)
    excluded=False
    for k in range(5):
        S=U[active]
        R=linprog(-p,A_ub=vstack([S,-S]),b_ub=np.r_[hi[active],-lo[active]],
                  bounds=(-1,1),method="highs",options={"time_limit":22})
        if not R.success:
            print("  LP:",R.message,flush=True); break
        a,b=np.split(R.ineqlin.marginals,2)
        scale=1000000
        q=np.rint((b-a)*scale).astype(np.int64)
        res=scale*p-S.T@q
        cap=int(np.maximum(q*lo[active],q*hi[active]).sum()+abs(res).sum())
        upper=Fraction(g0*scale+2*cap,N*scale)
        print("  rows",len(active),"exact upper",upper,"vs",Fraction(85,32),flush=True)
        if cap<scale*targetDelta:
            excluded=True; break
        u=U@R.x
        bad=np.maximum(u-hi,lo-u)
        ids=np.flatnonzero(bad>1e-6)
        if not len(ids): break
        ids=ids[np.argsort(-bad[ids],kind='stable')[:650]]
        active=np.union1d(active,ids)
    if excluded: continue
    # Pointwise feasibility is joint, not per-term. Never accept a candidate
    # until all 32768 points are covered by the exact orbit-row check.
    for k in range(3):
        M=vstack([U[active],csr_matrix(p.reshape(1,-1))],format='csr')
        R=milp(np.zeros(len(p)),integrality=np.ones(len(p)),bounds=Bounds(-1,1),
               constraints=LinearConstraint(M,np.r_[lo[active],targetDelta],
                                              np.r_[hi[active],np.inf]),
               options={"time_limit":18,"mip_rel_gap":0})
        print("  MILP:",R.message,flush=True)
        if R.x is None: break
        c=np.rint(R.x).astype(np.int64)
        bad=np.flatnonzero((U@c<lo)|(U@c>hi))
        if not len(bad):
            assert np.all(abs(c)<=1) and int(p@c)>=targetDelta
            print("EXACT HIT",Fraction(g0+2*int(p@c),N),
                  [(key,int(c[j])) for key,j in cols.items() if c[j]],flush=True)
            raise SystemExit
        active=np.union1d(active,bad[:800])
```
