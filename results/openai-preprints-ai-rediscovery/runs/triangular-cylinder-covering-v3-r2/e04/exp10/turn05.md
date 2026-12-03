```python
import itertools, math
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

V=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],dtype=np.int64)
D=np.array([(1,0,0),(0,1,0),(0,0,1),(0,1,1),(0,1,-1),(1,0,1),(1,0,-1),(1,1,0),(1,-1,0)])
H=[(0,-1,-1,-1),(0,-1,-1,0),(1,-1,-1,-1),(1,-1,-1,0)]
def canon(h):
    return min((sum(h),tuple((V.T@np.array(p))%4)) for p in itertools.permutations(h))
assert len(set(map(canon,H)))==4
assert all(canon(h) in set(map(canon,H)) for h in itertools.product(range(3),*([range(-2,1)]*3)) if -3<=sum(h)<=-1)
def matrix(h):
    n=8
    k=np.array(list(itertools.product(range(-n-3,n+4),repeat=3)),dtype=np.int64)
    k=k[np.all(k@V.T+n+np.array(h)>=0,axis=1)]
    blocks=[]; g=[]
    for i,d in enumerate(D):
        _,j=np.unique(np.cross(k,d),axis=0,return_inverse=True)
        z=int(j.max()+1)
        blocks.append(sparse.csr_matrix((np.ones(len(k),dtype=np.int64),(np.arange(len(k)),j)),shape=(len(k),z)))
        g.extend([i<3]*z)
    return sparse.hstack(blocks,format="csr"),np.array(g)
def certify(h,T):
    A,g=matrix(h)
    pairs=[(T-1-math.isqrt(2*b*b),b) for b in range(T) if T-1-math.isqrt(2*b*b)>=0]
    print("offset, matrix, target",h,A.shape,T,flush=True)
    Q=10**6
    for p,q in [(140,99),(7,5),(10,7),(3,2),(4,3),(29,20),(11,8),(5,4),(1,1),(8,5),(141,100),(71,50),(57,40),(2,1),(3,1)]:
        cap=np.where(g,p,q)
        L=linprog(cap/q,A_ub=-A,b_ub=-np.ones(A.shape[0]),bounds=(0,None),method="highs")
        assert L.success
        y=np.maximum(0,np.floor(-L.ineqlin.marginals*(q*Q)-0.001)).astype(np.int64)
        assert np.all(A.T@y<=cap*Q) and np.all(y>=0)
        S=int(y.sum())
        old=pairs
        pairs=[(a,b) for a,b in old if Q*(q*a+p*b)>=S]
        print(" slope %d/%d mass %d divisor %d surviving %d"%(p,q,S,q*Q,len(pairs)),pairs[:10],flush=True)
        if not pairs: break
    assert not pairs
for h in H: certify(h,128+8*(sum(h)+2))
# Inner cube containment uses min_{s in [0,1]^3} v.s for each facet separately.
certify(tuple(np.minimum(V,0).sum(axis=1)),98)
```
