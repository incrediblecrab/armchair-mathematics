```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
from math import comb
from itertools import product
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, block_diag, vstack

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def candidates():
    for z,v,e in product(range(2), range(14), range(53)):
        if 3*z+2*v+e > 52: continue
        for s in range(117,121):
            t=s-4*z-3*v-2*e
            if not 0 <= t <= 119: continue
            M=(z,v,e,t)
            if sum(M)<=64 or s-117>=min(4-i for i,m in enumerate(M) if m):continue
            for n in range(7,37):
                if C(n,2)*(s-116)>-63*z-12*v+7*e+6*t:break
                if all(sum(m*C(n-7,j-i) for i,m in enumerate(M))<=C(n,j)
                       for j in range(n+1)):
                    yield n,M

# Score after restriction to a consistent pattern with u positives, width w:
# refine it to width seven, then retain only terms of strictly positive value.
@lru_cache(None)
def score(w,u,orientation):
    return sum(C(7-w,i)*max(0,orientation-u-i) for i in range(8-w))

@lru_cache(None)
def reductions(n):
    rows=[]; rhs=[]
    # Send k coordinates to one variable with prescribed signs, or fix them
    # to constants. Sum over random placements, keeping the other n-k
    # coordinates untouched. Test both orientations after the operation.
    for k in range(1,n-6):
        for h in range(k+1):
            den=C(n,k)*C(k,h)
            for orient,cap in ((3,52),(4,116)):
                fixed=[0]*4; folded=[0]*4
                for b in range(4):
                    for i in range(b+1):
                        for j in range(8-b):
                            free=k-i-j
                            ways=C(b,i)*C(7-b,j)*C(n-7,free)
                            if not ways:continue
                            plus=C(free,h-i)
                            minus=C(free,h-j)
                            fixed[b]+=ways*plus*score(7-i-j,b-i,orient)
                            if i+j:
                                folded[b]+=ways*(plus*score(8-i-j,b-i+1,orient)
                                                 +minus*score(8-i-j,b-i,orient))
                            else:folded[b]+=ways*plus*score(7,b,orient)
                rows.append(fixed);rhs.append(cap*den)
                if k>=2:
                    rows.append(folded);rhs.append(cap*den)
    return list(zip(rows,rhs))

R=list(candidates())
print("before reductions",len(R),"arity/profile pairs",flush=True)
R=[(n,M) for n,M in R if all(sum(i*j for i,j in zip(row,M))<=rhs
                               for row,rhs in reductions(n))]
print("after exact random signed block reductions",len(R),
      "pairs,",len(set(M for n,M in R)),"profiles",Counter(n for n,M in R),flush=True)

# A marked-coordinate LP with an exact disaggregation by its total positive
# degree D. Thus D times the number of negative incidences is linear, and
# sums to an upper bound on the number of unordered conflicting pattern pairs.
# Also demand coverage of pairs with any nonnegative type weight w by using
# the bound sum_b w_b p_b <= max(w)*D (or D minus forced low-weight roots).
def root(n,M):
    active=[b for b,m in enumerate(M) if m]
    B=len(active); b=np.array(active); m=np.array([M[i] for i in active])
    S=4-b; g=int(S@m)-116
    # Variables are local counts p_b, q_b; the counts free at root are m-p-q.
    ub=[]; rhs=[]
    def add(a,c,k):
        ub.append(np.r_[a,c]);rhs.append(k)
    eye=np.eye(B)
    for i in range(B):
        add(eye[i],eye[i],m[i])
        if b[i] in (0,1):add(eye[i],0*eye[i],int(b[i]))
    for j in range(n):
        pos=np.array([C(n-7,j-i+1) for i in b])
        neg=np.array([C(n-7,j-i) for i in b])
        free=np.array([C(n-8,j-i) for i in b])
        cap=C(n-1,j)-int(free@m)
        add(pos-free,-free,cap)
        add(-free,neg-free,cap)
    # Minimum arity: fix the root in either direction, normalizing the width.
    for o,lim in ((3,52),(4,116)):
        base=np.array([score(7,int(i),o) for i in b])
        pos=np.array([score(6,max(0,int(i)-1),o) for i in b])
        neg=np.array([score(6,int(i),o) for i in b])
        add(pos-base,-base,lim-int(base@m))
        add(-base,neg-base,lim-int(base@m))
    # Three choices of signed pair fold, summed over the other coordinate.
    for flip in range(3):
        def row(i,x):
            # x,y = 0 positive, 1 negative, 2 absent.
            cnt=[i,7-i,n-7]; cnt[x]-=1
            def gain(x,y):
                if flip==2:x,y=y,x
                if x==2:
                    return (1 if y==0 else -1 if y==1 else 0) if flip else 0
                if y==2:return 0
                if (x==y)==bool(flip):return -(4-i)
                return (4-i)+(1 if y==0 else -1)
            return sum(c*gain(x,y) for y,c in enumerate(cnt))
        free=np.array([row(i,2) for i in b])
        add(np.array([row(i,0) for i in b])-free,
            np.array([row(i,1) for i in b])-free,-(n-1)*g-int(free@m))
    U=np.array(ub,dtype=float); rhs=np.array(rhs,dtype=float)
    scale=np.maximum(1,np.maximum(np.max(abs(U),axis=1),abs(rhs)))
    U/=scale[:,None];rhs/=scale
    dr=np.r_[np.ones(B),np.zeros(B)]
    def opt(c,**kw):
        return linprog(c,A_ub=U,b_ub=rhs,bounds=(0,None),method="highs",**kw)
    lo=opt(dr);hi=opt(-dr)
    if not lo.success or not hi.success:return 2,None
    Ds=range(max(0,int(np.ceil(lo.fun-1e-7))),int(np.floor(-hi.fun+1e-7))+1)
    blocks=[];gl=[]
    for d in Ds:
        # The singleton positives are unique, and for (5,2) each positive
        # vertex has <=11 incident edges; truncate impossible degree splits.
        T=np.column_stack([U,-rhs])
        U2=[np.r_[dr,-d],np.r_[-dr,d]]
        if 2 in active:
            U2.append(np.r_[eye[active.index(2)],np.zeros(B),-11])
        blocks.append(csr_matrix(np.vstack((T,U2))))
        G=np.zeros((2*B+2,2*B+1))
        G[0,-1]=1;G[1:2*B+1,:2*B]=np.eye(2*B)
        G[-1,B:2*B]=d
        gl.append(G)
    if not gl:return 2,None
    F=np.hstack(gl)
    U=block_diag(blocks,format="csr")
    res=linprog(-F[-1],A_ub=U,b_ub=np.zeros(U.shape[0]),A_eq=csr_matrix(F[:-1]),
                b_eq=np.r_[n,b*m,(7-b)*m],bounds=(0,None),method="highs")
    return res.status,round(-res.fun-C(sum(M),2),3) if res.success else None

# Sample across the frontier instead of spending the budget on 497 near-duplicates.
order=sorted(R,key=lambda z:(z[1][0],z[1][1],z[1][2],z[0]))
take=sorted(set([round(i*(len(order)-1)/min(49,len(order)-1))
                 for i in range(min(50,len(order)))])) if len(order)>1 else list(range(len(order)))
for i in take:
    n,M=order[i]
    print(n,M,"root LP status / pair slack",root(n,M),flush=True)
```
