```python
import itertools as it
from collections import Counter
import numpy as np

# Every independent family of same-fiber swaps in a zero-quotient
# singleton subprofile puts a translate of a binary cube in one core
# hole set. Compute its exact maximum dimension. Only nonzero directions
# up to sign are needed; translating a cube reverses any edge.
d = 6
q = 3**d
p = 3**np.arange(d)
V = (np.arange(q)[:,None]//p%3).astype(np.int16)
add = (((V[:,None,:]+V[None,:,:])%3) @ p).astype(np.int16)
neg = (((-V)%3) @ p).astype(np.int16)
reps = np.flatnonzero(np.arange(q)<neg)
occ = np.array(list(it.product(range(3),repeat=8)),dtype=np.int16)
sz = occ.sum(1)
def cube_exists(H,k):
    if k==0: return bool(np.any(H))
    def rec(A,span,lo,n):
        if len(A)<2**n: return False
        mask=np.zeros(q,dtype=bool); mask[A]=True
        dirs=reps[lo:]
        if not len(dirs): return False
        ix=mask[add[dirs[:,None],A]]
        for j in np.flatnonzero(ix.sum(1)>=2**(n-1)):
            a=dirs[j]
            if a in span: continue
            if n==1: return True
            span2=np.concatenate((span,add[a,span],add[neg[a],span]))
            if rec(A[ix[j]],span2,lo+int(j)+1,n-1): return True
        return False
    return rec(np.flatnonzero(H),np.array([0],dtype=int),0,k)

# A matching of s independent within-fiber differences may be built
# greedily. After i differences, each coset of their i-space contains
# at most cap(i) points of any one fiber. If a fiber still has more
# than cap(i) unused points and residual split capacity, it extends.
# Enumerate all possible orders, using only proven cap bounds. The
# bounds 1,2,4,9 in dimensions 0,1,2,3 are independently checked below.
for f in (2,3):
    n=3**f
    B=(0,)+tuple(3**j for j in range(f))
    third=neg[add[:n,:n]]
    best=[0]
    def extend(S,P):
        best[0]=max(best[0],len(S))
        for j,x in enumerate(P):
            if len(S)+len(P)-j<=best[0]: break
            block={int(third[x,y]) for y in S}
            extend(S+(x,),tuple(y for y in P[j+1:] if y not in block))
    banned=set(B)|{int(third[x,y]) for x,y in it.combinations(B,2)}
    extend(B,tuple(x for x in range(n) if x not in banned))
    print("verified cap bound",f,best[0],flush=True)
cap=(1,2,4,9,27,81,243)
from functools import lru_cache
@lru_cache(None)
def rank_bound(m,z,used):
    i=sum(used)
    result=i
    for j in range(3):
        if used[j]>=min(z[j],m[j]-z[j]) or m[j]-2*used[j]<=cap[i]:
            continue
        u=list(used); u[j]+=1
        result=max(result,rank_bound(m,z,tuple(u)))
    return result

profiles=[(a,b,14-a-b) for a in range(15) for b in range(15-a)
          if b<=14-a-b and (b+2*(14-a-b))%3==0]
for extra in (0,4,13,41,80,121,368):
    U=V[list(tuple(p)+(0,extra))]
    S=((occ @ U)%3) @ p
    H=np.bincount(sz*q+S,minlength=17*q).reshape(17,q)==0
    # j<=7 suffices. For j<=3 the cube dimension cannot exceed j;
    # truncate each answer at min(j,6), without claiming equality above it.
    lim={}
    for j in range(1,8):
        bound=min(d,j,int(H[15-j].sum()).bit_length()-1)
        while bound and not cube_exists(H[15-j],bound): bound-=1
        lim[j]=bound
    killed={}; residual=[]
    for m in profiles:
        for z in it.product(*(range(a+1) for a in m)):
            j=sum(z)
            if not 1<=j<=7 or (z[1]+2*z[2])%3: continue
            k=rank_bound(m,z,(0,0,0))
            if k>lim[j]:
                killed[m]=(z,k,lim[j]); break
        else: residual.append(m)
    print("extra",extra,"cube dimension limits for j=1..7",list(lim.values()),
          "profile eliminations",len(killed),"survivors",residual,flush=True)
    if killed: print("elimination sample",next(iter(killed.items())),flush=True)
```
