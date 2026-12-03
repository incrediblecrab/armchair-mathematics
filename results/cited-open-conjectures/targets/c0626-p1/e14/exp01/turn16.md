```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# In the marked-triple branch, fix an actual factorization of the residual
# 27 terms into THREE disjoint nine-atoms. Each block has vector sum zero.
# Build its joint, three-block complete MacWilliams transform. The block
# partition is fixed across all forms, not re-chosen for each direction.
start=monotonic()
def comps(n):
    return [(n-b-c,b,c) for b in range(n+1) for c in range(n-b+1)]
U=comps(9)
def perm(x,s,t):
    return tuple(x[(s*(j-t))%3] for j in range(3))
@lru_cache(None)
def cyc(x):
    return min(perm(x,1,t) for t in range(3))
@lru_cache(None)
def neg(x):
    return cyc(perm(x,-1,0))
def pc(X):
    return min(tuple(sorted(perm(x,s,t) for x in X))
               for s in (1,-1) for t in range(3))
def dc(X):
    R=tuple(sorted(cyc(x) for x in X))
    return min(R,tuple(sorted(neg(x) for x in R)))
def wt(x):return x[1]-x[2]
L=[x for x in U if wt(x)%3==0]
S=sorted(set(map(cyc,U)))
PR=sorted({pc(X) for X in product(L,repeat=3)})
DU=sorted({dc(X) for X in product(S,repeat=3) if sum(map(wt,X))%3==0})
const=pc(((9,0,0),)*3)
PR.remove(const)
ix={p:i for i,p in enumerate(DU)}
print("nine-block joint transform: primal nonconstant orbits",len(PR),
      "dual orbits",len(DU),flush=True)

@lru_cache(None)
def four(x):
    u=np.zeros((10,10),np.int64);w=u.copy();u[0,0]=1
    for j,k in enumerate(x):
        for _ in range(k):
            rot=((u,w),(-w,u-w),(w-u,-u))
            U,W=u.copy(),w.copy()
            U[1:]+=rot[j][0][:-1];W[1:]+=rot[j][1][:-1]
            U[:,1:]+=rot[-j][0][:,:-1];W[:,1:]+=rot[-j][1][:,:-1]
            u,w=U,W
    return u,w

# Each dual row sums over distinct permutations of its three (cyclically
# normalized) block profiles. This gives INTEGER orbit-sums without ever
# assuming that the code admits a permutation of the marked blocks.
lookup={x:i for i,x in enumerate(U)}
T=np.array([[[int(four(x)[0][b,c]),int(four(x)[1][b,c])]
             for a,b,c in U] for x in U],np.int64)
J=np.array([[lookup[x] for x in X] for X in [const]+PR])
def trace(X):
    u,w=1,0
    for j,x in enumerate(X):
        a,b=T[J[:,j],lookup[x]].T
        u,w=u*a-w*b,u*b+w*a-w*b
    return 2*u-w
mult=lambda p:comb(9,p[0])*comb(9-p[0],p[1])
A=[];v=[]
for X in DU:
    orb=set(permutations(X))
    v.append(len(orb)*mult(X[0])*mult(X[1])*mult(X[2]))
    col=sum(trace(p) for p in orb)
    assert col[0]==2*v[-1]
    A.append(col[1:])
A=np.stack(A);v=np.array(v,np.int64)
one=ix[dc(((9,0,0),)*3)]
assert v[one]==1 and np.all(A[one]==2)
absent=set()
for k in product(range(10),repeat=3):
    if sum(k)%3==0 and sum(k)%9!=0:
        absent.add(ix[dc(tuple((9-i,i,0) for i in k))])
pair_in=ix[dc(((7,1,1),(9,0,0),(9,0,0)))]
pair_cross=ix[dc(((8,1,0),(8,0,1),(9,0,0)))]
assert v[pair_in]+v[pair_cross]==27*26
print("forced zero orbit-sums",len(absent),"pair rows",pair_in,pair_cross,flush=True)

def modular(A,b,e):
    M=3**e; A=A%M;b=b%M
    while M>1 and len(b):
        loc=np.nonzero(A%3)
        if not len(loc[0]):
            if np.any(b%3):return False
            A//=3;b//=3;M//=3
            continue
        i,j=int(loc[0][0]),int(loc[1][0])
        A[[0,i]]=A[[i,0]];A[:,[0,j]]=A[:,[j,0]]
        b[[0,i]]=b[[i,0]]
        f=A[1:,0]*pow(int(A[0,0]),-1,M)%M
        A=(A[1:,1:]-f[:,None]*A[0,1:])%M
        b=(b[1:]-f*b[0])%M
    return True

def check(d,b,good):
    q=3**d;H=q//2
    exact=[one]+sorted(absent)
    mat=np.vstack([A[:,good],(A[pair_in]+A[pair_cross])[good]])
    rhs=-np.r_[v,v[pair_in]+v[pair_cross]]
    rhs[one]+=q;rhs[-1]+=2*b*q
    exact.append(len(rhs)-1)
    E=16;M=3**E
    sc=np.full(len(rhs),3**(E-d),np.int64);sc[exact]=1
    if not modular((mat%M)*sc[:,None],(rhs%M)*sc,E):
        return "exact congruence exclusion"
    D=H*mat-rhs[:,None];D=np.vstack([D,-D[exact]])
    den=np.maximum(1,np.abs(D).max(axis=1));F=D/den[:,None]
    r=linprog(np.zeros(F.shape[1]),A_ub=-F,b_ub=np.zeros(len(F)),
              A_eq=np.ones((1,F.shape[1])),b_eq=[1],method="highs")
    if r.success:return "LP passes"
    k=len(D)
    r=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[F.T,-np.ones(F.shape[1])],
              b_ub=np.zeros(F.shape[1]),A_eq=[np.r_[np.ones(k),0]],b_eq=[1],
              bounds=[(0,None)]*k+[(None,None)],method="highs")
    if r.success and r.fun<0:
        z=[round(10**36*x/int(s)) for x,s in zip(r.x[:-1],den)]
        exact=sum(int(a)*row.astype(object) for a,row in zip(z,D) if a)
        if max(exact)<0:
            return "exact positivity exclusion (%d nonzero multipliers)"%sum(a!=0 for a in z)
    return "unresolved"

for d in (7,6):
    for b in range(6):
        maxlayer=([23]+[24]*5) if d==7 else ([18]+[19]*5)
        good=[]
        for i,p in enumerate(PR):
            n=np.sum(p,axis=0)
            if any(all(2*s<=k<=maxlayer[s] for k,s in zip(n,t)) for t in comps(b)):
                good.append(i)
        print("rank",d,"doubled sites",b,"retained directions",len(good),
              check(d,b,good),"elapsed",round(monotonic()-start,1),flush=True)
```
