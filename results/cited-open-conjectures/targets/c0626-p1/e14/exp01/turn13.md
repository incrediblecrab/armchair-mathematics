```python
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Mark a site of multiplicity m, translate it to 0, and remove it.
# For the N remaining distinct sites, condition the binary-indicator
# enumerator on a nonzero homogeneous direction with layer sizes p.
# F_t counts zero subsets of layer composition t. For every multi-index i,
# the coefficient of X^i in 3^d F(X_0-1,X_1-1,X_2-1) is divisible by
# (1-omega)^(N-|i|), by the character product. The coefficient is rational
# integral, so its 3-adic valuation is at least ceil((N-|i|)/2).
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
def atom_partitions(N,m,d):
    allowed=[j for j in range(4,2*d+2) if not 15-m<=j<=15]
    bad=sum(1<<j for j in range(15-m,16))
    facts=[]
    def visit(left,lo,mask,path):
        if not left:
            facts.append(path);return
        for j in allowed:
            if lo<=j<=left and not bad&(mask<<j):
                visit(left-j,j,mask|(mask<<j),path+(j,))
    visit(N,4,1,())
    return facts

@lru_cache(None)
def atom_shapes(k,d):
    # The zero layer is linear of rank <=d-1. The nonzero layers are
    # affine and may use that smaller homogeneous rank only after lifting.
    return [(k-b-c,b,c) for b in range(k+1) for c in range(k-b+1)
            if (b-c)%3==0 and not (b==c==0 and k>2*d-1)]

@lru_cache(None)
def can_tile(t,atoms,d):
    if not atoms:return t==(0,0,0)
    if sum(t)!=sum(atoms):return False
    for s in atom_shapes(atoms[-1],d):
        rem=tuple(a-b for a,b in zip(t,s))
        if min(rem)>=0 and can_tile(rem,atoms[:-1],d):return True
    return False

@lru_cache(None)
def fact_splits(N,m,d):
    groups={}
    for atoms in atom_partitions(N,m,d):
        for bits in product(range(2),repeat=len(atoms)):
            A=tuple(a for a,k in zip(atoms,bits) if k)
            B=tuple(a for a,k in zip(atoms,bits) if not k)
            groups.setdefault(sum(A),set()).add((A,B))
    return groups

def profile_ok(p,m,d):
    N=sum(p)
    groups=fact_splits(N,m,d)
    tlist=[]
    for t in product(*(range(n+1) for n in p)):
        s=tuple(a-b for a,b in zip(p,t))
        if t>s or (t[1]-t[2])%3:continue
        if any(can_tile(t,A,d) and can_tile(s,B,d)
               for A,B in groups.get(sum(t),())):
            tlist.append((t,s))
    if not tlist or tlist[0][0]!=(0,0,0):return False
    E=(N+1)//2-d
    I=np.array([i for i in product(*(range(n+1) for n in p))
                if (N-sum(i)+1)//2>d],np.int64)
    if not len(I):return True
    bt=np.array([[comb(a,b) if b<=a else 0 for b in range(N+1)]
                 for a in range(N+1)],np.int64)
    def terms(T):
        T=np.array(T,np.int64)
        return (1-2*(T.sum(axis=1)%2))[None,:]*(
            bt[T[None,:,0],I[:,None,0]]*bt[T[None,:,1],I[:,None,1]]
            *bt[T[None,:,2],I[:,None,2]])
    TT,SS=zip(*tlist)
    W=terms(TT)+terms(SS)*np.any(np.array(TT)!=np.array(SS),axis=1)
    W*=np.power(3,E+d-(N-I.sum(axis=1)+1)//2)[:,None]
    return modular(W[:,1:],-W[:,0],E)

def ordinary_after_pruning(N,m,d,good):
    if not good:return "no direction"
    du=[(a,b,N-a-b) for a in range(N//3+1) for b in range(a,(N-a)//2+1)]
    idx=lambda a,b,c:du.index(tuple(sorted((a,b,c))))
    I=np.array(du)
    def trace(p):
        u=np.zeros((N+1,N+1),np.int64);w=u.copy();u[0,0]=1
        for j,k in enumerate(p):
            for _ in range(k):
                rot=((u,w),(-w,u-w),(w-u,-u))
                U,W=u.copy(),w.copy()
                U[1:]+=rot[j][0][:-1];W[1:]+=rot[j][1][:-1]
                U[:,1:]+=rot[-j][0][:,:-1];W[:,1:]+=rot[-j][1][:,:-1]
                u,w=U,W
        return (2*u-w)[I[:,1],I[:,2]]
    v=np.array([comb(N,a)*comb(N-a,b) for a,b,c in du],np.int64)
    A=np.stack([trace(p) for p in good],axis=1)
    eq={0:1,idx(N-2,1,1):0}
    lengths=fact_splits(N,m,d)
    for j in range(1,N):
        if j not in lengths:eq[idx(N-j,j,0)]=0
    q=3**d; rhs=-v.copy()
    for i,z in eq.items():rhs[i]+=q*z
    E=16;M=3**E
    sc=np.full(len(v),3**(E-d),np.int64)
    sc[list(eq)]=1
    if not modular((A%M)*sc[:,None],(rhs%M)*sc,E):return "exact integrality exclusion"
    D=(q//2)*A-rhs[:,None]
    D=np.vstack([D,-D[list(eq)]])
    den=np.maximum(1,np.abs(D).max(axis=1))
    F=D/den[:,None]
    k=len(D)
    r=linprog(np.r_[np.zeros(k),1],A_ub=np.c_[F.T,-np.ones(len(good))],
              b_ub=np.zeros(len(good)),A_eq=[np.r_[np.ones(k),0]],b_eq=[1],
              bounds=[(0,None)]*k+[(None,None)],method="highs")
    if r.success and r.fun < -1.e-9:
        z=[round(10**36*x/int(s)) for x,s in zip(r.x[:-1],den)]
        if np.max(sum(int(a)*row.astype(object) for a,row in zip(z,D) if a))<0:
            return "exact positivity exclusion"
    return "not excluded"

for d in (7,6):
    for m in (5,4,3,2,1,6):
        N=30-m
        pr=[(a,b,N-a-b) for a in range(N) for b in range((N-a)//2+1)
            if (N-a-2*b)%3==0]
        good=[p for p in pr if profile_ok(p,m,d)]
        print("rank",d,"partition",f"{m}+1^{N}","directions",len(pr),"->",len(good),
              ordinary_after_pruning(N,m,d,good),"elapsed",round(monotonic()-start,1),
              flush=True)
        if 0<len(good)<=12:print("surviving profiles",good,flush=True)
        if monotonic()-start>257:raise SystemExit
```
