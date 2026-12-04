```python
from itertools import product, combinations
from functools import lru_cache
from math import comb, isqrt, ceil
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Couple the two child LPs of a pivot column: a second column has ONE
# 3x3 incidence table across the original 53 rows, shared by both children.
# Choose a pivot maximal in (negative degree, positive degree).
ranges={
20:[(3,8,9),(4,10,12),(5,12,14),(6,15,16),(7,18,19)],
21:[(2,5,7),(3,7,10),(4,9,12),(5,12,15),(6,15,17),(7,18,20),(8,22,22)],
22:[(2,6,8),(3,6,11),(4,9,14),(5,12,16),(6,15,19),(7,18,22),(8,22,24),(9,26,26)],
23:[(2,6,10),(3,6,13),(4,9,15),(5,11,18),(6,14,20),(7,17,22),(8,21,25),(9,26,27)],
24:[(2,7,11),(3,6,13),(4,8,16),(5,11,19),(6,14,21),(7,17,23),(8,21,26),(9,26,28)],
25:[(2,7,12),(3,5,15),(4,8,17),(5,11,20),(6,14,22),(7,17,24),(8,21,26),(9,26,29)],
26:[(1,10,10),(2,8,13),(3,5,15),(4,7,18),(5,10,20),(6,13,23),(7,17,25),(8,21,27),(9,26,29)],
27:[(1,11,11),(2,8,14),(3,6,16),(4,7,19),(5,10,21),(6,13,23),(7,17,26),(8,21,28),(9,26,29)],
28:[(1,11,12),(2,9,14),(3,6,16),(4,7,19),(5,10,21),(6,13,24),(7,17,26),(8,21,28),(9,26,30)]
}
# W has row/column states (+,-,free), and W[-,-] is 0 or 1 since
# two rows with identical two-element negative support cannot conflict.
@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
caps=np.array([(1+isqrt(1+8*i))//2 for i in range(531)])

def allowed(n,W):
    ok=np.ones(len(W),bool)
    for s,t in product(range(2),repeat=2):
        J=np.flatnonzero(ok)
        if not len(J): break
        T=W[J]
        I=[(2,2),(s,2),(2,t),(s,t)]
        P=np.array([5-(i==0)-(j==0) for i,j in I])
        M=np.array([2-(i==1)-(j==1) for i,j in I])
        X=np.array([T[:,i,j] for i,j in I])
        width=np.max((X>0)*(P+M)[:,None],axis=0)
        h=np.minimum(n-2,np.maximum(width,caps[(P*M)@X]))
        one=(M==1)@X
        good=((M==0)@X<=1) & (((P*(M==1))@X)*2>=one*(one-1))
        for v in np.unique(h):
            H=np.flatnonzero((h==v)&good)
            if not len(H): continue
            L=np.array([[C(v-int(p+m),k-int(m)) for p,m in zip(P,M)]
                        for k in range(v+1)])
            Y=X[:,H]
            g=(L@Y<=np.array([C(v,k) for k in range(v+1)])[:,None]).all(axis=0)
            for r in (1,2):
                count=(M==r)@Y
                g &= count<=C(v,r)
                for i in np.flatnonzero(M==0):
                    g &= (Y[i]==0)|(count<=C(v,r)-C(v-int(P[i]),r))
            good[H]=g
        ok[J]=good
    return ok

def tables(n,types,a,b):
    chunks=[]
    for c,e in types:
        if (e,c)>(b,a): continue
        u,v,w,z=np.indices((min(a,c)+1,min(a,e)+1,min(b,c)+1,2)).reshape(4,-1)
        T=np.array([u,v,a-u-v,w,z,b-w-z,c-u-w,e-v-z,
                    53-a-b-c-e+u+v+w+z]).T.reshape(-1,3,3)
        ok=(T.min(axis=(1,2))>=0)
        # When xy is a negative edge, row xy must cover every other
        # edge at x not having plus y, and vice versa, with its five pluses.
        ok &= (z==0)|((b-1-w<=5)&(e-1-v<=5))
        # A_xy meets the negative support of every other row without
        # plus x or y. No coordinate has negative degree greater than b.
        ok &= (z==0)|(53-a-c+u-1<=5*b)
        T=T[ok]
        T=T[allowed(n,T)]
        if len(T): chunks.append(T)
    return np.concatenate(chunks) if chunks else np.zeros((0,3,3),int)

def test(n,W,a,b):
    if not len(W): return True,0
    Q=np.array([a,b,53-a-b])
    x=np.array([[a,0],[0,b],[0,0]]) # pivot incidences (not another column)
    eq=[np.ones(len(W),int),*W[:,:,:2].reshape(-1,6).T]
    rhs=[n-1,4*a,2*a,5*b,b,5*Q[2],2*Q[2]]
    lo=[]; demand=[]
    for i,j in combinations(range(3),2):
        lo.append(W[:,i,0]*W[:,j,1]+W[:,i,1]*W[:,j,0])
        demand.append(Q[i]*Q[j]-x[i,0]*x[j,1]-x[i,1]*x[j,0])
    for mask in range(1,8):
        I=[i for i in range(3) if mask>>i&1]
        m=sum(Q[I])
        S=W[:,I,:].sum(axis=1)
        ab=S[:,0]*S[:,1]
        X=x[I].sum(axis=0); ab0=X[0]*X[1]
        for j in range(0,5):
            k=C(j+1,2)
            lo.append(ab+k*(ab>0))
            demand.append(C(m,2)+j*m-k-ab0-k*int(ab0>0))
    V=np.array(eq+lo).T; g=np.array(rhs+demand)
    res=linprog(np.zeros(len(g)),A_ub=np.vstack([-V,g]),b_ub=[0]*len(V)+[-1],
                bounds=[(None,None)]*len(eq)+[(None,0)]*len(lo),method="highs")
    if not res.success: return False,len(W)
    y=np.rint(res.x*10**7).astype(np.int64)
    y[len(eq):]=np.minimum(y[len(eq):],0)
    # Check all signs exactly; correct any rounding error by the count row.
    if max(map(abs,y))>10**12:
        y=y.astype(object)
    y[0]+=max(0,-int((V@y).min()))
    return bool(g@y<0),len(W)

for n,R in ranges.items():
    types=[(a,b) for b,lo,hi in R for a in range(lo,hi+1)]
    live=[]; stats=Counter()
    for a,b in types:
        if n*b<106: continue
        W=tables(n,types,a,b)
        dead,k=test(n,W,a,b)
        stats["exact exclusion" if dead else "unexcluded"]+=1
        if not dead: live.append((a,b,k))
    print("n",n,dict(stats),"remaining maximal columns (plus,minus,#pair tables)",
          live,flush=True)
```
