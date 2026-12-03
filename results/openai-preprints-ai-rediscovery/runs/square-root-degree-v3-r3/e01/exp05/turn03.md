```python
import math, time
from itertools import product, combinations_with_replacement
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction

@lru_cache(None)
def component(b,h):
    states=list(combinations_with_replacement(range(b+1),h))
    idx={s:i for i,s in enumerate(states)}
    cols=list(product(range(b+1),repeat=h))
    ci=np.array([idx[tuple(sorted(c))] for c in cols])
    K=np.array([[sum((-1)**i*math.comb(r,i)*math.comb(b-r,j-i)
                       for i in range(max(0,j-b+r),min(j,r)+1))
                 for j in range(b+1)] for r in range(b+1)],dtype=np.int64)
    ca=np.array(cols)
    W=np.array([np.bincount(ci,weights=K[np.array(s),ca].prod(axis=1),
                            minlength=len(states)) for s in states],dtype=np.int64)
    return W,np.array(list(map(sum,states))),np.array([idx[tuple(b-x for x in s[::-1])] for s in states])

def table(gs,d):
    W=np.ones((1,1),dtype=np.int64)
    j=np.array([0]); cp=np.array([0])
    for g in gs:
        V,u,v=component(*g)
        W=np.kron(W,V); j=np.add.outer(j,u).ravel()
        cp=(cp[:,None]*len(v)+v).ravel()
    n=sum(b*h for b,h in gs); pos=np.flatnonzero(2*j<n)
    w=2*W[0,pos]*(n-2*j[pos])
    A=W[np.ix_(np.flatnonzero((j>d)&(j%2==1)),pos)]
    A=A//np.gcd.reduce(abs(A),axis=1)[:,None]
    return n,w,A,pos,cp

def parity(A):
    r,m=A.shape
    if np.any(A.sum(axis=1)%2): return
    Q=1<<28
    B=np.column_stack((A,A.sum(axis=1)//2))%Q
    piv=[]; cols=list(range(m)); rows=[]
    for i in range(r):
        while True:
            odd=np.nonzero(B[i:,:m]%2)
            if len(odd[0]): break
            if np.any(B[i:,m]%2): return
            Q//=2
            if Q<=1: break
            B[i:]//=2
        if Q<=1: break
        t,c=i+odd[0][0],int(odd[1][0])
        B[[i,t]]=B[[t,i]]
        v=(B[i]*pow(int(B[i,c]),-1,Q))%Q
        rows.append((np.flatnonzero(v[:m]%2),int(v[m]%2)))
        piv.append(c); cols.remove(c)
        B[i+1:]=(B[i+1:]-B[i+1:,c,None]*v)%Q
    z=[0]*m
    for j,c in enumerate(cols): z[c]=2<<j
    for c,(inds,e) in zip(piv[::-1],rows[::-1]):
        a=e
        for j in inds: a ^= z[j]
        z[c]=a
    return z,len(cols)

def globalbound(n,d):
    n,w,A,*_=table(((n,1),),d)
    lp=linprog(-w,A_eq=A,b_eq=np.zeros(len(A)),bounds=(-1,1))
    Q=2**20
    y=np.rint(Q*lp.eqlin.marginals).astype(np.int64)
    return Fraction(int(abs(Q*w+y@A).sum()),Q*(1<<n))

def search(gs,d,cap=22):
    n,w,A,pos,cp=table(gs,d)
    key=' '.join(f'{b}x{h}' for b,h in gs)
    p=parity(A)
    if p is None: return key,'2-adic inconsistency'
    z,k=p; mask=[a>>1 for a in z]
    phase=np.array([1-2*(a%2) for a in z],dtype=np.int64)
    uniq,ix=np.unique(mask,return_inverse=True)
    wt=np.zeros(len(uniq),dtype=np.int64); np.add.at(wt,ix,w*phase)
    AA=np.zeros((len(A),len(uniq)),dtype=np.int64)
    for i,j in enumerate(ix): AA[:,j]+=phase[i]*A[:,i]
    # Relax all residual parity constraints except exact pair identifications.
    bounds=[(1,1) if u==0 else (-1,1) for u in uniq]
    lp=linprog(-wt,A_eq=AA,b_eq=np.zeros(len(A)),bounds=bounds,method="highs")
    target=math.isqrt(d*4**n)+1
    if lp.success:
        Q=2**14
        y=np.rint(Q*np.clip(lp.eqlin.marginals,-1e6,1e6)).astype(np.int64)
        assert Q*int(abs(wt).sum())+int(abs(y).max(initial=0))*int(abs(AA).sum())<2**62
        v=Q*wt+y@AA
        ub=int(np.where(uniq==0,v,abs(v)).sum())
        if ub<Q*target: return key,f'parity+dual exclusion k={k} col={len(uniq)} ub={float(Fraction(ub,Q*(1<<n))):.6f}'
    if k>cap: return key,f'OPEN k={k} folded={len(uniq)}/{len(w)}'
    T=np.zeros(1<<k,dtype=np.int32)
    for u,v in zip(uniq,wt): T[int(u)]=v
    for i in range(k):
        V=T.reshape(-1,2,1<<i); a,b=V[:,0].copy(),V[:,1].copy()
        V[:,0],V[:,1]=a+b,a-b
    cand=np.flatnonzero(T>=target)
    ub=T.max()/(1<<n)
    for a in cand:
        t=phase*np.array([1-2*((int(a)&u).bit_count()%2) for u in mask])
        if np.all(A@t==0):
            assert int(w@t)==T[a]
            return key,f'HIT n={n} d={d} T={int(w@t)} negative positive-half full-state indices={list(map(int,pos[t<0]))}'
    return key,f'parity enumeration exclusion k={k} candidates={len(cand)} ub={ub:.6f}'

for n,d in [(13,5),(15,7),(17,5),(19,9)]:
    f=globalbound(n,d)
    print("unrestricted symmetric dual upper",n,d,f,float(f),flush=True)

families={
(17,5):[
 ((4,4),(1,1)),((4,1),(4,3),(1,1)),((4,2),(4,2),(1,1)),
 ((3,5),(2,1)),((3,1),(3,4),(2,1)),((3,2),(3,3),(2,1)),
 ((2,8),(1,1)),((2,4),(2,4),(1,1)),((2,5),(2,3),(1,1)),
 ((5,3),(2,1)),((5,2),(5,1),(2,1)),((3,4),(5,1)),
 ((5,2),(4,1),(3,1)),((4,3),(5,1)),((3,3),(4,2)),
 ((4,2),(3,3)),((3,1),(4,1),(5,2)),((4,1),(4,1),(4,1),(5,1))],
(19,9):[
 ((3,6),(1,1)),((3,1),(3,5),(1,1)),((3,2),(3,4),(1,1)),
 ((2,9),(1,1)),((2,6),(2,3),(1,1)),((2,5),(2,4),(1,1)),
 ((4,4),(3,1)),((4,1),(4,3),(3,1)),((4,2),(4,2),(3,1)),
 ((6,3),(1,1)),((6,2),(6,1),(1,1)),((5,3),(4,1)),
 ((5,2),(5,1),(4,1)),((7,2),(5,1)),((7,1),(7,1),(5,1)),
 ((8,1),(6,1),(5,1)),((9,1),(6,1),(4,1)),((5,2),(3,3)),
 ((4,3),(7,1)),((3,4),(7,1)),((2,6),(7,1)),((9,2),(1,1))]}
for (n,d),ls in families.items():
    seen=set()
    for gs in ls:
        if tuple(sorted(gs)) in seen: continue
        seen.add(tuple(sorted(gs)))
        print(n,d,*search(gs,d),flush=True)
```
