```python
from functools import lru_cache
from itertools import product, combinations
from math import comb
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# A profile of an actual direction is possible only if EACH of its three
# layers is itself a cap avoiding 15, in one lower affine dimension.
# Compute hereditary profile restrictions for all subhistograms of the
# squarefree-to-five-doubles cases. No zero-total assumption on a layer.
start=monotonic()
@lru_cache(None)
def transform(n):
    pr=[(a,b,n-a-b) for a in range(n//3+1) for b in range(a,(n-a)//2+1)
        if (a,b,n-a-b)!=(0,0,n)]
    du=[(n-b-c,b,c) for b in range(n+1) for c in range(b,n-b+1) if (b-c)%3==0]
    I=np.array(du)
    v=np.array([comb(n,a)*comb(n-a,b) for a,b,c in du],np.int64)
    def trace(p):
        u=np.zeros((n+1,n+1),np.int64)
        w=u.copy();u[0,0]=1
        for j,k in enumerate(p):
            for _ in range(k):
                rot=((u,w),(-w,u-w),(w-u,-u))
                U,W=u.copy(),w.copy()
                U[1:]+=rot[j][0][:-1];W[1:]+=rot[j][1][:-1]
                U[:,1:]+=rot[-j][0][:,:-1];W[:,1:]+=rot[-j][1][:,:-1]
                u,w=U,W
        return (2*u-w)[I[:,1],I[:,2]]
    assert np.array_equal(trace((n,0,0)),2*v)
    return pr,{p:i for i,p in enumerate(du)},np.stack([trace(p) for p in pr],axis=1),v

# Exact normalized cap maxima in ranks <=3. A spanning cap can be moved
# to contain the affine basis, after which the only rule is -x-y not in X.
def smallcap(r):
    pts=list(product(range(3),repeat=r))
    basis={tuple([0]*r)}|{tuple(int(i==j) for i in range(r)) for j in range(r)}
    third=lambda x,y:tuple((-a-b)%3 for a,b in zip(x,y))
    def visit(X,left):
        best=len(X)
        while left:
            if len(X)+len(left)<=best:break
            x=left.pop()
            bad={third(x,y) for y in X}
            best=max(best,visit(X+[x],[z for z in left if z not in bad]))
        return best
    no={third(x,y) for x,y in combinations(basis,2)}
    return visit(list(basis),[p for p in pts if p not in basis|no])
cap=[smallcap(i) for i in range(4)]
assert cap==[1,2,4,9]

# live[r,n,b]: not excluded in affine rank AT MOST r, length n, b
# doubled sites and n-2b single sites. Empty hyperplanes are permitted.
live={}
def profiles(r,n,b):
    pr=transform(n)[0]
    good=[]
    for j,p in enumerate(pr):
        found=False
        for x in range(min(b,p[0]//2)+1):
            for y in range(min(b-x,p[1]//2)+1):
                k=(x,y,b-x-y)
                if 2*k[2]<=p[2] and all(live[r-1,z,t] for z,t in zip(p,k)):
                    found=True;break
            if found:break
        if found:good.append(j)
    return good

def excludes(r,n,b,good,total=False):
    pr,ix,A,v=transform(n)
    if total:
        good=[j for j in good if (pr[j][1]+2*pr[j][2])%3==0]
    if not good:return True
    q=3**r
    H=q//2
    eq={}
    if n>=2:eq[ix[n-2,1,1]]=2*b
    if n>=3:eq[ix[n-3,0,3]]=0
    if n>=15:eq[ix[n-15,0,15]]=0
    if n%3==0 and total:eq[ix[0,0,n]]=1
    rhs=-v.copy()
    for i,z in eq.items():rhs[i]+=q*z
    D=H*A[:,good]-rhs[:,None]
    D=np.vstack([D,-D[list(eq)]]) if eq else D
    D=D[np.any(D!=0,axis=1)]
    if not len(D):return False
    if np.any(np.max(D,axis=1)<0):return True
    den=np.maximum(1,np.abs(D).max(axis=1))
    F=D/den[:,None]
    res=linprog(np.zeros(len(good)),A_ub=-F,b_ub=np.zeros(len(F)),
                A_eq=np.ones((1,len(good))),b_eq=[1],method="highs")
    if res.success:return False
    k=len(D)
    res=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[F.T,-np.ones(len(good))],
                b_ub=np.zeros(len(good)),A_eq=[np.r_[np.ones(k),0]],
                b_eq=[1],bounds=[(0,None)]*k+[(None,None)],method="highs")
    if not res.success or res.fun>=0:return False
    z=[round(10**36*x/int(s)) for x,s in zip(res.x[:-1],den)]
    cert=sum(int(a)*row.astype(object) for a,row in zip(z,D) if a)
    return np.max(cert)<0

for r in range(8):
    for n in range(31):
        for b in range(min(5,n//2)+1):
            k=n-b
            key=(r,n,b)
            if r==0 or k==0:
                live[key]=k<=1;continue
            if live[r-1,n,b]:
                live[key]=True;continue
            if (r<4 and k>cap[r]) or k<=r:
                live[key]=False;continue
            # Removing a singleton, or one index of a double, preserves
            # both avoidance and the upper bound on rank.
            if (n>2*b and not live[r,n-1,b]) or (b and not live[r,n-1,b-1]):
                live[key]=False;continue
            if n<15 and r<4:
                live[key]=True;continue
            good=profiles(r,n,b)
            live[key]=not excludes(r,n,b,good)
    maxima=[max([n for n in range(2*b,31) if live[r,n,b]],default=-1)
            for b in range(6)]
    print("rank <=",r,"maximum length not excluded, b=0..5:",maxima,flush=True)
    if r>=5:
        summary=[]
        for b in range(6):
            if not live[r,30,b]:
                summary.append((b,0,"excluded hereditarily"));continue
            good=profiles(r,30,b)
            pp=transform(30)[0]
            cnt=sum((pp[j][1]+2*pp[j][2])%3==0 for j in good)
            summary.append((b,cnt,"excluded" if excludes(r,30,b,good,True)
                            else "not excluded"))
        print("  zero-total length 30 in EXACT rank: (doubles, retained profiles, verdict)",
              summary,flush=True)
print("elapsed",round(monotonic()-start,1))
```
