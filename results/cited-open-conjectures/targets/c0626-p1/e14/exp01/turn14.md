```python
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# If there is a triple at a site, remove three copies, not the whole site.
# Every affine zero subset of the remaining 27 terms extends to a full
# factorization with that marked triple. Enumerate the possible lengths
# before imposing their forced zeros on all hereditary enumerators.
def facts(left, lo, path):
    if left == 0:
        sums = {0}
        for j in path:
            sums |= {s+j for s in sums}
        if 15 not in sums:
            yield path
        return
    for j in range(lo, min(left,17)+1, 3):
        yield from facts(left-j,j,path+(j,))
F = list(facts(27,3,(3,)))
assert F == [(3,9,9,9)]
print("Full affine-atom factorizations containing a marked triple:",F,flush=True)
# D(C_3^(d+1)) <=17 justifies the upper bound even at d=7. Both a zero
# subset and its complement in the residual sequence factor into atoms.
# Thus every residual subsequence avoids the six lengths below.
bad=(3,6,12,15,21,24)
start=monotonic()

def modular(A,b,e):
    M=3**e
    A=A%M; b=b%M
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

@lru_cache(None)
def transform(n):
    pr=[(a,b,n-a-b) for a in range(n//3+1) for b in range(a,(n-a)//2+1)
        if (a,b,n-a-b)!=(0,0,n)]
    du=[(n-b-c,b,c) for b in range(n+1) for c in range(b,n-b+1) if (b-c)%3==0]
    I=np.array(du)
    v=np.array([comb(n,a)*comb(n-a,b) for a,b,c in du],np.int64)
    def trace(p):
        u=np.zeros((n+1,n+1),np.int64);w=u.copy();u[0,0]=1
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

live={}
def profiles(r,n,b):
    good=[]
    for j,p in enumerate(transform(n)[0]):
        if any(2*(b-x-y)<=p[2] and
               all(live[r-1,z,k] for z,k in zip(p,(x,y,b-x-y)))
               for x in range(min(b,p[0]//2)+1)
               for y in range(min(b-x,p[1]//2)+1)):
            good.append(j)
    return good

def classify(r,n,b,total=False):
    pr,ix,A,v=transform(n)
    good=profiles(r,n,b)
    if total:
        good=[j for j in good if (pr[j][1]-pr[j][2])%3==0]
    if not good:return "no direction",0
    q=3**r
    eq={ix[n,0,0]:1}
    if n>=2:eq[ix[n-2,1,1]]=2*b
    for j in bad:
        if j<=n:eq[ix[n-j,0,j]]=0
    if total:eq[ix[0,0,n]]=1
    A=A[:,good]
    rhs=-v.copy()
    for i,z in eq.items():rhs[i]+=q*z
    E=16;M=3**E
    sc=np.full(len(v),3**(E-r),np.int64);sc[list(eq)]=1
    if not modular((A%M)*sc[:,None],(rhs%M)*sc,E):
        return "dual integrality",len(good)
    D=(q//2)*A-rhs[:,None]
    D=np.vstack([D,-D[list(eq)]])
    if np.any(np.max(D,axis=1)<0):return "one-row separation",len(good)
    den=np.maximum(1,np.abs(D).max(axis=1))
    G=D/den[:,None]
    res=linprog(np.zeros(len(good)),A_ub=-G,b_ub=np.zeros(len(G)),
                A_eq=np.ones((1,len(good))),b_eq=[1],method="highs")
    if res.success:return "not excluded",len(good)
    k=len(D)
    res=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[G.T,-np.ones(len(good))],
                b_ub=np.zeros(len(good)),A_eq=[np.r_[np.ones(k),0]],
                b_eq=[1],bounds=[(0,None)]*k+[(None,None)],method="highs")
    if res.success and res.fun<0:
        z=[round(10**36*x/int(s)) for x,s in zip(res.x[:-1],den)]
        cert=sum(int(a)*row.astype(object) for a,row in zip(z,D) if a)
        if np.max(cert)<0:return "exact separating functional",len(good)
    return "not excluded",len(good)

cap=[1,2,4,9]
for r in range(8):
    for n in range(28):
        for b in range(min(5,n//2)+1):
            key=r,n,b
            if r==0 or not n:live[key]=n-b<=1;continue
            if live[r-1,n,b]:live[key]=True;continue
            if (r<4 and n-b>cap[r]) or n-b<=r:live[key]=False;continue
            if (n>2*b and not live[r,n-1,b]) or (b and not live[r,n-1,b-1]):
                live[key]=False;continue
            live[key]=classify(r,n,b)[0]=="not excluded"
    maxima=[max([n for n in range(2*b,28) if live[r,n,b]],default=-1) for b in range(6)]
    print("rank <=",r,"hereditary maxima for 0..5 doubled sites:",maxima,flush=True)
    if r>=5:
        print("  total zero, exact rank, 27 terms:",
              [(b,*classify(r,27,b)) if live[r,27,b] else (b,"hereditarily excluded")
               for b in range(6)],flush=True)

# For each partition with >=20 odd sites and at least one triple, identify
# precisely which residual spectra are still compatible with these checks.
def parts(n,lo=1,p=(),odds=0):
    if not n:
        if odds>=20:yield p
        return
    if odds+n//lo>=20:
        for m in range(lo,n+1):
            yield from parts(n-m,m,p+(m,),odds+m%2)
ps=list(parts(30))
for r in (6,7):
    results=Counter()
    for p in ps:
        if max(p)<3:
            results["no marked triple"]+=1;continue
        other=list(p);m=max(other);other.remove(m)
        if m>3:other.append(m-3)
        if max(other)>2:
            results["two disjoint triples"]+=1;continue
        b=other.count(2)
        s=classify(r,27,b)[0] if live[r,27,b] else "hereditarily excluded"
        results[s]+=1
    print("rank",r,"partition counts",dict(results),flush=True)
print("elapsed",round(monotonic()-start,1))
```
