```python
from itertools import product, combinations_with_replacement
from functools import lru_cache
from math import comb,isqrt
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

# Width 7, sigma=-1. Include a Graham-Pollak cut: in any subfamily
# of m rows let H join pairs having at least two conflicting columns.
# An independent set in H is an exact biclique partition of a clique,
# so has size <= 1 + the number k of active columns in the subfamily.
# Turan then gives e(H) >= j*m - choose(j+1,2)*(1+k) for every j>=0.
# Total conflict incidences exceed choose(m,2) by at least e(H).

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def cap(E):
    return max(7,(1+isqrt(1+8*E))//2)

@lru_cache(None)
def layercol(n,p,m):
    return np.array([C(n-p-m,k-m) for k in range(n+1)],dtype=np.int64)

def subsets(q):
    return [tuple(i for i in range(3) if s>>i&1)
            for s in range(1,8) if all(q[i] for i in range(3) if s>>i&1)]

def candidates(q,n):
    Q=np.array(q)
    pairs2=[(a,b) for a in range(q[2]+1) for b in range(q[2]+1-a)]
    ts=np.array([(a0,a1,a2,0,b1,b2)
                 for a0 in range(q[0]+1) for b1 in range(min(q[1],1)+1)
                 for a1 in range(q[1]-b1+1) for a2,b2 in pairs2],dtype=np.int64)
    A,B=ts[:,:3].T,ts[:,3:].T
    ok=(A[1]+2*A[2]+6*B[1]+5*B[2]>=n-1) if n>7 else np.ones(len(ts),bool)
    ts=ts[ok]
    for plus in (False,True):
        A,B=ts[:,:3].T,ts[:,3:].T
        F=Q[:,None]-A-B
        rr=[(7-r,r,F[r]) for r in range(3)]
        rr+=([(6-r,r,A[r]) for r in range(3)] if plus else
             [(7-r,r-1,B[r]) for r in (1,2)])
        E=sum(p*m*c for p,m,c in rr)
        ok=np.ones(len(ts),bool)
        # Exact child capacity after opposite-within-row compression.
        # n-1>=7 in all nontrivial cases; using cap>=7 is a relaxation.
        for h in range(7,n):
            idx=np.flatnonzero(np.where(h==n-1,E>=C(h,2),
                                (E>=C(h,2)) & (E<C(h+1,2))))
            if h==7:
                idx=np.union1d(idx,np.flatnonzero(E<C(7,2)))
            if not len(idx):
                continue
            cnt=np.array([c[idx] for p,m,c in rr])
            caps=np.array([layercol(h,p,m) for p,m,c in rr])
            good=(cnt.T@caps<=layercol(h,0,0)).all(axis=1)
            pure=sum((c[idx] for p,m,c in rr if m==0),np.zeros(len(idx),int))
            good &= pure<=1
            for r in (1,2):
                count=sum((c[idx] for p,m,c in rr if m==r),np.zeros(len(idx),int))
                good &= count<=C(h,r)
                for p,m,c in rr:
                    if m==0:
                        good &= (c[idx]==0) | (count<=C(h,r)-C(h-p,r))
            one=sum((c[idx] for p,m,c in rr if m==1),np.zeros(len(idx),int))
            oneplus=sum((p*c[idx] for p,m,c in rr if m==1),np.zeros(len(idx),int))
            good &= 2*oneplus>=one*(one-1)
            ok[idx]=good
        ts=ts[ok]
    return ts

def exc(q,n,ts):
    if not len(ts): return "empty"
    A,B=ts[:,:3].T,ts[:,3:].T
    eq=[np.ones(len(ts),np.int64),*A,*B]
    rhs=[n,*[(7-r)*q[r] for r in range(3)],*[r*q[r] for r in range(3)]]
    lo=[]; demand=[]
    for r,s in combinations_with_replacement(range(3),2):
        lo.append(A[r]*B[s]+(A[s]*B[r] if s!=r else 0))
        demand.append(C(q[r],2) if r==s else q[r]*q[s])
    for sub in subsets(q):
        m=sum(q[r] for r in sub)
        ab=sum(A[r] for r in sub)*sum(B[r] for r in sub)
        for j in range(1,min(8,m)):
            t=C(j+1,2)
            lo.append(ab+t*(ab>0))
            demand.append(C(m,2)+j*m-t)
    X=np.array(eq+lo).T; b=rhs+demand
    res=linprog(np.zeros(len(b)),A_ub=np.vstack([-X,b]),
                b_ub=[0]*len(ts)+[-1],
                bounds=[(None,None)]*7+[(None,0)]*len(lo),method="highs")
    if not res.success: return "survives"
    y=[Fraction(x).limit_denominator(10**6) for x in res.x]
    from math import lcm
    D=lcm(*(x.denominator for x in y))
    Y=np.array([int(x*D) for x in y],dtype=object)
    assert (X@Y>=0).all() and np.dot(b,Y)<0 and (Y[7:]<=0).all()
    return "dual"

for q0 in range(2):
    for q1 in range(8 if q0 else 14):
        q=(q0,q1,53-3*q0-2*q1)
        E=6*q1+10*q[2]
        counts={}; live=[]
        for n in range(7,cap(E)+1):
            if (sum(q[r]*layercol(n,7-r,r) for r in range(3))>layercol(n,0,0)).any():
                continue
            ts=candidates(q,n)
            ans=exc(q,n,ts)
            counts[ans]=counts.get(ans,0)+1
            if ans=="survives": live.append((n,len(ts)))
        print(q,"cap",cap(E),"cases",counts,"unexcluded",live,flush=True)
```
