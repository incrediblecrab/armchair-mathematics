```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Compress each equal pair to one column. A dual symbol 0,1,2 on that
# column means selecting 0,1,2 occurrences; symbol 1 has two indexed lifts.
def partitions(n, lo=1, p=(), odds=0):
    if not n:
        if odds >= 20:
            yield p
        return
    if odds+n//lo >= 20:
        for m in range(lo,n+1):
            yield from partitions(n-m,m,p+(m,),odds+m%2)

def comps(n):
    return [(n-b-c,b,c) for b in range(n+1) for c in range(n-b+1)]

@lru_cache(None)
def act(a,s,t):
    v=[0]*3
    for i in range(3):
        v[(s*i+t)%3]=a[i]
    return tuple(v)

@lru_cache(None)
def canon(a,b,dual):
    # A primal translation adds (1|1); a dual translation adds (2|1)
    # because the original indexed sequence has total zero.
    return min((act(a,s,t*(2 if dual else 1)),act(b,s,t))
               for s in (1,-1) for t in range(3))

@lru_cache(None)
def fourier(a):
    n=sum(a)
    u=np.zeros((n+1,n+1),dtype=np.int64)
    w=u.copy()
    u[0,0]=1
    for j,k in enumerate(a):
        for _ in range(k):
            z=((u,w),(-w,u-w),(w-u,-u))
            U,W=u.copy(),w.copy()
            U[1:,:]+=z[j][0][:-1,:]
            W[1:,:]+=z[j][1][:-1,:]
            U[:,1:]+=z[-j][0][:,:-1]
            W[:,1:]+=z[-j][1][:,:-1]
            u,w=U,W
    return u,w

@lru_cache(None)
def setup(f):
    o=30-2*f
    allp=list(product(comps(f),comps(o)))
    wt=lambda a:a[1]+2*a[2]
    pr=sorted({canon(a,b,False) for a,b in allp if (2*wt(a)+wt(b))%3==0})
    du=sorted({canon(a,b,True) for a,b in allp if (wt(a)+wt(b))%3==0})
    c=canon((f,0,0),(o,0,0),False)
    pr.remove(c)
    raw=np.array(du,dtype=int)
    def col(a,b):
        u,w=(v[raw[:,0,1],raw[:,0,2]] for v in fourier(a))
        s,t=(v[raw[:,1,1],raw[:,1,2]] for v in fourier(b))
        return 2*u*s-w*s-u*t-w*t
    mult=lambda a:comb(sum(a),a[0])*comb(a[1]+a[2],a[1])
    v=np.array([mult(a)*mult(b) for a,b in du],np.int64)
    A=np.stack([col(a,b) for a,b in pr],axis=1)
    assert np.array_equal(col(*c),2*v)
    return o,pr,{p:i for i,p in enumerate(du)},A,v

def instance(p):
    t=[m//2 for m in p]
    h=[m%2 for m in p]
    f=sum(t)
    o,pr,index,A,v=setup(f)
    # A site and its odd residual, if present, must have the same symbol.
    states={(0,0,0,0)}
    for j,k in zip(t,h):
        states |= ({(a+j,b,c+k,d) for a,b,c,d in states} |
                   {(a,b+j,c,d+k) for a,b,c,d in states})
    ok=np.array([(a[0],a[1],b[0],b[1]) in states for a,b in pr])
    A=A[:,ok]
    eq={}
    def seteq(a,b,z):
        i=index[canon(a,b,True)]
        assert eq.get(i,z)==z
        eq[i]=z
    # Differences are zero exactly at equal sites. A cap triple of sum
    # zero must consist of three copies of the same site.
    if f>=2:
        seteq((f-2,1,1),(o,0,0),sum(j*(j-1) for j in t))
    seteq((f,0,0),(o-2,1,1),0)
    if f:
        seteq((f-1,1,0),(o-1,0,1),sum(j*k for j,k in zip(t,h)))
    for k in range(min(f,3)+1):
        seteq((f-k,k,0),(o-3+k,3-k,0),
              sum(comb(j,k)*comb(l,3-k) for j,l in zip(t,h)))
    # Every summand of the indexed 15-subset coefficient is nonnegative.
    targets=set()
    for a in comps(f):
        j=15-a[1]-2*a[2]
        if 0<=j<=o:
            b=(o-j,j,0)
            targets.add(index[canon(a,b,True)])
            seteq(a,b,0)
    return A,v,eq,len(targets)

def check(A,v,eq,d):
    q=3**d
    H=q//2
    exact=np.array(list(eq),dtype=int)
    rhs=-v.copy()
    for i,z in eq.items():
        rhs[i]+=q*z
    D=H*A-rhs[:,None]
    D=np.vstack((D,-D[exact]))
    den=np.maximum(1,np.abs(D).max(axis=1))
    F=(D/den[:,None]).T
    k=len(D)
    # Most cases are feasible relaxations. Use the smaller feasibility
    # problem first; only report exclusion after exact separation.
    r=linprog(np.zeros(F.shape[0]),A_ub=-F.T,b_ub=np.zeros(k),
              A_eq=np.ones((1,F.shape[0])),b_eq=[1],method="highs")
    if r.success:
        return "LP passes"
    if r.status!=2:
        return "unresolved"
    r=linprog(np.r_[np.zeros(k),1.],A_ub=np.c_[F,-np.ones(len(F))],
              b_ub=np.zeros(len(F)),A_eq=[np.r_[np.ones(k),0]],b_eq=[1],
              bounds=[(0,None)]*k+[(None,None)],method="highs")
    if not r.success or r.fun>=0:
        return "unresolved"
    co=[(i,round(10**36*y/int(den[i]))) for i,y in enumerate(r.x[:-1]) if y>0]
    cert=sum(z*D[i].astype(object) for i,z in co)
    return "exactly excluded" if max(cert)<0 else "unresolved"

start=monotonic()
ps=list(partitions(30))
assert len(ps)==74
for f in range(6):
    o,pr,du,A,v=setup(f)
    print("pairs, odds, nonconstant primal orbits, dual orbits:",
          f,o,len(pr),len(du),flush=True)
done=Counter()
for f in range(6):
    group=[p for p in ps if sum(x//2 for x in p)==f]
    tally=Counter()
    for p in group:
        A,v,eq,nt=instance(p)
        for d in (7,6,5):
            verdict=check(A,v,eq,d)
            tally[d,verdict]+=1
            done[d,verdict]+=1
        if monotonic()-start>265:
            print("budget stop after partition",p,"partial totals",sorted(done.items()),flush=True)
            raise SystemExit
    print("pairs",f,"partitions",len(group),"zero target orbits",nt,
          "rank results",sorted(tally.items()),"seconds",round(monotonic()-start,1),flush=True)
```
