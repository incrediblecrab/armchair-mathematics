```python
import itertools
from functools import lru_cache
from fractions import Fraction
from math import comb
import numpy as np
from scipy.optimize import linprog

# Strengthen the quartic pooled test with simultaneous one-bit restrictions.
# Q(t) = 8 E_t f. If U,V are the positive/negative child polynomials,
# 2Q=(1+t)U+(1-t)V and sum_i U_i = nQ+(1-t)Q'.
# Only use floating point to propose prices; every cut is checked in integers.
g, d, M = 8, 4, 32
def orbit(q):
    return {tuple(s*a*(t**j) for j,a in enumerate(q))
            for s,t in itertools.product((-1,1), repeat=2)}

def canon(q):
    return max(orbit(q))

def code(A):
    return A @ np.array([161**j for j in range(5)], dtype=np.int64)

def cost(h):
    a,b = list(h),list(reversed(h))
    n = len(a)-1
    i=j=val=0
    while i<=n and j<=n:
        if not a[i]:
            i+=1
        elif not b[j]:
            j+=1
        else:
            t=min(a[i],b[j])
            val+=t*(i-j)**2
            a[i]-=t
            b[j]-=t
    return val

def mean_cost(h):
    s=sum((len(h)-1-2*j)*v for j,v in enumerate(h))
    m=sum(h)
    if not m:
        return 0
    k,r=divmod(s,m)
    return m*k*k+(2*k+1)*r

def basis(n):
    return np.array([[sum((-1)**l*comb(j,l)*comb(n-j,k-l)
                          for l in range(max(0,k-n+j),min(j,k)+1))
                      if j<=n else 0 for k in range(n+1)]
                     for j in range(5)],dtype=np.int64)

universe=set()
for mu,a,u,v in itertools.product(range(9),range(65),(-1,1),(-1,1)):
    odd=4*(u-v)-a
    even=4*(u+v)-mu
    left=64-mu*mu-a-abs(odd)
    if left<abs(even):
        continue
    for b in range(-left,left+1):
        if abs(b)+abs(even-b)<=left:
            universe.add(canon((mu,a,b,odd,even-b)))
Q=np.array(sorted(universe),dtype=np.int64)
print("canonical grid candidates",len(Q),flush=True)

# Cheap projections are exact convex-hull cuts. Stronger LP separation is
# only needed if the candidate could affect the K=2 decision.
dirs=np.array([v for v in itertools.product((-1,0,1),repeat=4)
               if next((x for x in v if x),0)==1],dtype=np.int64).T
prev={(8,0,0,0,0):(0,0),(-8,0,0,0,0):(0,0)}
def price_bound(R,target,n,Y,raw):
    # For rows R_i summing to target, and integer costs Y_i to maximize,
    # n max(Y-p.R)+p.target is an upper bound. Scale to avoid loss of
    # precision and recompute using Python ints, including the final dot.
    out=raw
    ynorm=max(1,int(np.max(np.abs(Y))))
    res=linprog(-Y.astype(float)/ynorm, A_eq=np.vstack((np.ones(len(R)),R.T)),
                b_eq=np.r_[1.,target.astype(float)/n],
                bounds=(0,None),method="highs")
    if res.success:
        p=-res.eqlin.marginals[1:]*ynorm
        scale=4096
        pp=[int(round(x*scale)) for x in p]
        rem=max(scale*int(y)-sum(a*int(b) for a,b in zip(pp,r)) for r,y in zip(R,Y))
        out=min(out,(n*rem+sum(a*int(b) for a,b in zip(pp,target)))//scale)
    elif res.status==2:
        # Find a separating normal, and certify it over Z.
        sep=linprog(np.r_[np.zeros(4),-1.],
            A_ub=np.c_[n*R-target,np.ones(len(R))], b_ub=np.zeros(len(R)),
            bounds=[(-1,1)]*4+[(None,None)],method="highs")
        if sep.success:
            pp=np.rint(65536*sep.x[:4]).astype(np.int64)
            if np.max((n*R-target)@pp)<0:
                return None
    return out

globalmax=(Fraction(0),0,None)
for n in range(1,M+1):
    Z=np.array(sorted(prev),dtype=np.int64)
    keys=code(Z)
    idx=np.argsort(keys)
    Z,keys=Z[idx],keys[idx]
    costs=np.array([prev[tuple(z)][0] for z in Z],dtype=np.int64)
    means=np.array([prev[tuple(z)][1] for z in Z],dtype=np.int64)
    cap=np.array([comb(n,k) for k in range(n+1)],dtype=np.int64)
    raw=g*cap+Q@basis(n)
    ok=((raw>=0)&(raw<=2*g*cap)&(raw%(2*g)==0)).all(axis=1)
    if n<4:
        ok &= (Q[:,n+1:]==0).all(axis=1)
    nxt={}
    best=(-10**30,None)
    padbest=(-10**30,None)
    unresolved=0
    for j in np.flatnonzero(ok):
        q=Q[j]
        # U(1)=Q(1). Recover V from 2Q-(1+t)U=(1-t)V.
        I=np.flatnonzero(Z.sum(axis=1)==q.sum())
        U=Z[I]
        V=np.cumsum(2*q-U-np.pad(U[:,:-1],((0,0),(1,0))),axis=1)
        vk=code(V)
        J=np.searchsorted(keys,vk).clip(0,len(keys)-1)
        keep=(Z[J]==V).all(axis=1)
        if not keep.any():
            continue
        I,J=I[keep],J[keep]
        # U_i-Q=(1-t)(U_i-V_i)/2. Work with twice the derivative
        # row; the top component of U-V is identically zero.
        R=Z[I,:4]-Z[J,:4]
        target=2*np.arange(1,5)*q[1:]
        proj=R@dirs
        if ((target@dirs<n*proj.min(axis=0))|(target@dirs>n*proj.max(axis=0))).any():
            continue
        h=[int(z)//16 for z in raw[j]]
        rest=[int(z)-v for z,v in zip(cap,h)]
        N=cost(h)+cost(rest)
        L=mean_cost(h)+mean_cost(rest)
        Y=N-costs[I]-costs[J]
        # Each actual coordinate drops by at most one: pair inside both
        # children, paying +1 on average upon restoring the fixed bit.
        ub=n*min(1<<n,int(Y.max()))
        if ub>8*(1<<n):
            ub=price_bound(R,target,n,Y,ub)
            if ub is None:
                continue
        unresolved+=int(ub>8*(1<<n))
        tup=tuple(map(int,q))
        if ub>best[0]:
            best=(ub,tup)
        if n==M:
            # Beyond M pad the true active function first to M. Discard
            # further dummy drops; the padded child costs dominate the
            # integer-residual mean bound of each UNPOOLED child class.
            YY=N-means[I]-means[J]
            pu=n*min(1<<n,int(YY.max()))
            if pu>8*(1<<n):
                pu=price_bound(R,target,n,YY,pu)
            if pu is not None and pu>padbest[0]:
                padbest=(pu,tup)
        for t in orbit(tup):
            nxt[t]=(N,L)
    prev=nxt
    ratio=Fraction(best[0],4*(1<<n))
    if ratio>globalmax[0]:
        globalmax=(ratio,n,best[1])
    print("n",n,"profiles (signed)",len(prev),"Δ/4 <=",ratio,
          "uncertified at 2",unresolved,"worst",best[1],flush=True)
    if n==M:
        print("all larger arities: Δ/4 <=",Fraction(padbest[0],4*(1<<n)),padbest[1])
print("finite cap peak:",globalmax)
```
