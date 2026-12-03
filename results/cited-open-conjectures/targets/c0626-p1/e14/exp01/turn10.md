```python
from collections import Counter
from functools import lru_cache
from math import comb
from itertools import product
import numpy as np
from scipy.optimize import linprog

# Realizability check on the binary-indicator part of the complete dual
# enumerator. Every zero subset and its complement factor into minimal
# zero subsets. Only coefficient positions occurring as unions of parts of
# a permissible FULL factorization can be nonzero.
def parts(n,lo=1,p=(),odds=0):
    if not n:
        if odds>=20: yield p
        return
    if odds+n//lo>=20:
        for m in range(lo,n+1):
            yield from parts(n-m,m,p+(m,),odds+m%2)

@lru_cache(None)
def spectrum(N,m,d,three):
    # m=0: work in the affine lift F_3^(d+1); all lengths divisible by 3.
    # m>0: translate an anchor to 0 and remove its m copies. The N
    # remaining sites have total 0, contain no zero or opposite sites,
    # and a three-term zero subset uses three identical sites (cap).
    cap=2*(d+(m==0))+1
    allowed=[j for j in range(3,min(cap,N)+1)
             if (m or j%3==0) and not 15-m<=j<=15]
    bad=sum(1<<j for j in range(15-m,16))
    masks=set()
    facts=[]
    def visit(left,lo,n3,mask,path):
        if not left:
            facts.append(path)
            masks.add(mask)
            return
        for j in allowed:
            if j<lo or j>left or (j==3 and n3>=three):continue
            t=mask|(mask<<j)
            if not t&bad:
                visit(left-j,j,n3+(j==3),t,path+(j,))
    visit(N,3,0,1,())
    union=0
    for t in masks: union|=t
    return tuple(j for j in range(N+1) if union>>j&1),tuple(facts)

def consistent(A,b,e):
    M=3**e
    A=np.asarray(A,np.int64)%M
    b=np.asarray(b,np.int64)%M
    while M>1 and len(b):
        loc=np.nonzero(A%3)
        if not len(loc[0]):
            if np.any(b%3):return False
            A//=3; b//=3; M//=3
            continue
        i,j=int(loc[0][0]),int(loc[1][0])
        A[[0,i]]=A[[i,0]]; A[:,[0,j]]=A[:,[j,0]]
        b[[0,i]]=b[[i,0]]
        f=A[1:,0]*pow(int(A[0,0]),-1,M)%M
        A=(A[1:,1:]-f[:,None]*A[0,1:])%M
        b=(b[1:]-f*b[0])%M
    return True

@lru_cache(None)
def transform(N,anch):
    du=[(a,b,N-a-b) for a in range(N//3+1) for b in range(a,(N-a)//2+1)
        if anch or (b-a)%3==(N-2*a-b)%3==0]
    pr=([(a,b,N-a-b) for a in range(N) for b in range((N-a)//2+1)
         if (N-a-2*b)%3==0] if anch else du[1:])
    v=np.array([comb(N,a)*comb(N-a,b) for a,b,c in du],np.int64)
    I=np.array(du)
    def col(p):
        u=np.zeros((N+1,N+1),np.int64)
        w=u.copy();u[0,0]=1
        for j,k in enumerate(p):
            for _ in range(k):
                rot=((u,w),(-w,u-w),(w-u,-u))
                U,W=u.copy(),w.copy()
                U[1:]+=rot[j][0][:-1];W[1:]+=rot[j][1][:-1]
                U[:,1:]+=rot[-j][0][:,:-1];W[:,1:]+=rot[-j][1][:,:-1]
                u,w=U,W
        return (2*u-w)[I[:,1],I[:,2]]
    A=np.stack([col(p) for p in pr],axis=1)
    assert np.array_equal(col((N,0,0)),2*v)
    return {p:i for i,p in enumerate(du)},pr,A,v

def classify(p,m,d):
    other=list(p)
    if m:other.remove(m)
    N=30-m; q=3**d
    lengths,facts=spectrum(N,m,d,sum(j//3 for j in other))
    if not facts:return "no factorization"
    ix,pr,A,v=transform(N,bool(m))
    row=lambda *p:ix[tuple(sorted(p))]
    eq={0:1,row(N-2,1,1):sum(j*(j-1) for j in other),
        row(N-3,3,0):sum(comb(j,3) for j in other)}
    for j in range(N//2+1):
        if j in lengths or (not m and j%3):continue
        i=row(N-j,j,0)
        if eq.get(i,0)!=0:return "absent required atom"
        eq[i]=0
    sites={(0,0)}
    for k in other:
        sites|=({(a+k,b) for a,b in sites}|{(a,b+k) for a,b in sites})
    A=A[:,[j for j,(a,b,c) in enumerate(pr) if (a,b) in sites]]
    if not A.shape[1]:return "no directions"
    E=18; M=3**E
    scale=np.full(len(v),3**(E-d),np.int64)
    rhs=-v.copy()
    for i,z in eq.items():scale[i]=1;rhs[i]+=q*z
    if not consistent((A%M)*scale[:,None]%M,(rhs%M)*scale%M,E):
        return "dual integrality"
    # Test feasible LP first. Count only exactly verified separating
    # hyperplanes as exclusions, never a floating infeasibility status.
    D=(q//2)*A-rhs[:,None]
    D=np.vstack([D,-D[list(eq)]])
    den=np.maximum(1,np.abs(D).max(axis=1))
    F=D/den[:,None]
    r=linprog(np.zeros(F.shape[1]),A_ub=-F,b_ub=np.zeros(len(F)),
              A_eq=np.ones((1,F.shape[1])),b_eq=[1],method="highs")
    if r.success:return "not excluded"
    k=len(D)
    r=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[F.T,-np.ones(F.shape[1])],
              b_ub=np.zeros(F.shape[1]),A_eq=[np.r_[np.ones(k),0]],b_eq=[1],
              bounds=[(0,None)]*k+[(None,None)],method="highs")
    if r.success and r.fun<0:
        z=[round(10**36*x/int(s)) for x,s in zip(r.x[:-1],den)]
        cert=sum(int(a)*row.astype(object) for a,row in zip(z,D) if a)
        if np.max(cert)<0:return "dual positivity"
    return "not excluded"

ps=list(parts(30))
assert len(ps)==74
for d in (6,7):
    results={}
    for p in ps:
        for m in [0]+sorted(set(p),reverse=True):
            s=classify(p,m,d)
            if s!="not excluded":break
        results[p]=s
    print("rank",d,"out of 74",dict(Counter(results.values())),flush=True)
    live=[p for p in ps if results[p]=="not excluded"]
    print("live by odds:",sorted(Counter(sum(m%2 for m in p) for p in live).items()),
          "by maximum multiplicity:",sorted(Counter(max(p) for p in live).items()),flush=True)
    print("single-anchor family:")
    for m in range(1,12):
        p=(1,)*(30-m)+(m,)
        L,F=spectrum(30-m,m,d,0)
        print(m,results[p],"possible residual atom partitions",len(F),
              F if len(F)<=8 else "",flush=True)
```
