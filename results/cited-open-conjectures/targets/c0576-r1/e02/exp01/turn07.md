```python
from itertools import combinations, permutations, product
from functools import lru_cache
from math import lcm, gcd
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from time import monotonic

def mask(s):
    return sum(1 << i for i in s)

E=range(8)
B=[mask((i,i+4)) for i in range(4)]
X=B[0]|B[2]
Q=[i|j for i,j in combinations(B,2) if i|j!=X]
H=sorted(Q+[mask(s) for s in combinations(E,3)
            if not any(mask(s)&q==mask(s) for q in Q)])
aut=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:
        continue
    for flip in product(range(2),repeat=4):
        v=[pi[p%4]+4*((p//4)^flip[p%4]) for p in E]
        aut.append({h:mask(v[p] for p in E if h>>p&1) for h in H})
supports={n:[] for n in range(1,5)}
def extend(A,tail):
    if A and min(tuple(sorted(g[h] for h in A)) for g in aut)==A:
        supports[len(A)].append(A)
    for i,h in enumerate(tail):
        if all((h&k).bit_count()==2 for k in A) and not any(
            (h&j&k).bit_count()==2 for j,k in combinations(A,2)):
            extend(A+(h,),tail[i+1:])
extend((),H)

@lru_cache(None)
def compositions(n,k):
    if k==1:
        return np.array([[n]],dtype=np.int16)
    return np.concatenate([np.column_stack((np.full(len(r),i,dtype=np.int16),r))
                           for i in range(n+1) for r in [compositions(n-i,k-1)]])

@lru_cache(None)
def stargrid(a,p):
    qs=[q for q in E if q!=p]
    hs=[h for h in H if h>>p&1]
    mat=np.array([[h>>q&1 for h in hs] for q in qs],dtype=np.int16)
    counts=mat.sum(axis=0,dtype=np.int16)
    W=[]; S=[]; T=[]
    for s in range(min(7,a+1)):
        w=compositions(a-s,7)
        # w is the vector of integer parts. Fractional parts are <1,
        # with integral sum s. Every feasible integer demand is <= this cap.
        cap=w@mat+np.minimum(s,counts-1)
        W.append(w); S.append(np.full(len(w),s,dtype=np.int16)); T.append(cap)
    return qs,hs,mat,np.concatenate(W),np.concatenate(S),np.concatenate(T)

def star(a,m,A,p):
    qs,hs,mat,W,S,T=stargrid(a,p)
    marked=[j for j,h in enumerate(hs) if h in A]
    free=[j for j,h in enumerate(hs) if h not in A]
    U=np.array([min([m-1]+[a+int((hs[j]&h).bit_count()==2)-m for h in A])
                for j in free],dtype=np.int16)
    r=mat[:,marked].sum(axis=1)
    caps=a-1-(m-1)*r
    if np.min(caps)<0:
        return None
    good=np.ones(len(W),dtype=bool)
    for j in marked:
        good &= T[:,j]>=m
    for q in np.flatnonzero(r*m>a):
        good &= W[:,q]>=1
    if not np.any(good):
        return None
    z=np.maximum(0,np.minimum(T[good][:,free],U)-1)
    w=W[good]; s=S[good]
    phi=lambda z:z*(z-1)
    score=phi(z).sum(axis=1)
    scale=lcm(*range(1,m+1))
    g=np.array([k*(k-1)*scale//(k+1) for k in range(m)],dtype=np.int64)
    R=[]; F=[]
    for q,cap in enumerate(caps):
        # Both phi(z) and g(z)=phi(z)/(z+1) are increasing convex on
        # integral z>=0. A descending greedy fill maximizes their sum.
        x=np.sort(z[:,mat[q,free].astype(bool)],axis=1)[:,::-1]
        left=cap-np.cumsum(x,axis=1)+x
        x=np.minimum(x,np.maximum(0,left))
        R.append(g[x].sum(axis=1))
        F.append(phi(x).sum(axis=1))
    R=np.array(R).T
    # max (integer_parts + fractions).R, with each fraction <=1.
    residual=np.cumsum(np.sort(R,axis=1)[:,::-1],axis=1)
    extra=np.where(s>0,residual[np.arange(len(s)),np.maximum(0,s-1)],0)
    score=np.minimum(score,((w*R).sum(axis=1)+extra)//scale)
    score=np.minimum(score,np.sum(F,axis=0)//2)
    # Lagrange-price each of the 7 line budgets. For any nonnegative
    # prices, the separable convex reward minus linear costs is maximized
    # at an endpoint. Coordinate descent only proposes prices; every
    # upper bound here is valid irrespective of optimality.
    keep=score>=max(0,int(np.max(score))-24)
    dropped=int(np.max(score[~keep])) if np.any(~keep) else 0
    z=z[keep].astype(np.int32); score=score[keep]
    M=mat[:,free].astype(np.int32)
    prices=np.zeros((len(z),7),dtype=np.int32)
    reward=z-1
    penalty=np.zeros_like(z)
    for sweep in range(3):
        for q in (range(7) if sweep%2==0 else reversed(range(7))):
            js=np.flatnonzero(M[q])
            old=prices[:,q].copy()
            br=np.maximum(0,reward[:,js]-penalty[:,js]+old[:,None])
            ords=np.argsort(-br,axis=1)
            use=np.take_along_axis(z[:,js],ords,axis=1).cumsum(axis=1)>caps[q]
            val=np.take_along_axis(br,ords,axis=1)[np.arange(len(z)),use.argmax(axis=1)]
            val[~use.any(axis=1)]=0
            prices[:,q]=val
            penalty[:,js]+=(val-old)[:,None]
        score=np.minimum(score,prices@caps+(z*np.maximum(0,reward-penalty)).sum(axis=1))
    return max(dropped,int(score.max()))

def global_bound(a,m,A,scores):
    # For any lambda>=0 and mass w with w(H)>=m on marked H:
    # w.scores <= a*max_p(scores[p]+sum_{H:p}lambda_H)-m*sum lambda.
    M=np.array([[h>>p&1 for h in A] for p in E])
    fit=linprog([-m]*len(A)+[a],A_ub=np.column_stack([M,-np.ones(8)]),
                b_ub=-np.array(scores),bounds=[(0,None)]*len(A)+[(None,None)],
                method='highs')
    if not fit.success:
        return a*max(scores)
    lam=[Fraction(float(x)).limit_denominator(10000) for x in fit.x[:-1]]
    assert min(lam)>=0
    return int(a*max(scores[p]+sum(lam[j] for j,h in enumerate(A) if h>>p&1)
                     for p in E)-m*sum(lam))

start=monotonic()
for a,m,n in [(7,4,4),(13,7,3),(14,8,1)]:
    result=[]
    for A in supports[n]:
        scores=[star(a,m,A,p) for p in E]
        if None in scores:
            continue
        ub=n*m*(m-1)*(m-2)+global_bound(a,m,A,scores)
        target=(a-1)*(a-2)*(a-3)
        result.append((ub-target,A,scores))
    print("a,m,n",a,m,n,"excess upper bounds over 6*Euler threshold",
          sorted(v for v,_,_ in result),"worst",max(result,default=None),
          "seconds",round(monotonic()-start,1),flush=True)
    stargrid.cache_clear()
```
