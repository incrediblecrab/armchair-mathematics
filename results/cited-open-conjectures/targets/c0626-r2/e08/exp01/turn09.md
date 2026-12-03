```python
from itertools import product, combinations
from collections import Counter
import numpy as np

# Every eligible five-pair flat has the SAME center: taking two of each
# endpoint contributes 2*sum(F), independent of the matching. Compute the
# complement of the UNION of these flats, not holes in one projection.
def match(t):
    if not t:
        yield ()
    else:
        for j in range(1,len(t)):
            for q in match(t[1:j]+t[j+1:]):
                yield ((t[0],t[j]),)+q
M=np.array(list(match(tuple(range(10)))),dtype=np.int16)
coef=np.array([v for v in product(range(5),repeat=5)
               if any(v) and next(t for t in v if t)==1],dtype=np.int16)
inv=np.array([0,1,3,2,4],dtype=np.int16)
def rk(A):
    A=A.copy()%5
    k=0
    for j in range(A.shape[1]):
        p=np.flatnonzero(A[k:,j])
        if not len(p):continue
        i=k+p[0]; A[[i,k]]=A[[k,i]]
        A[k]=(A[k]*inv[A[k,j]])%5
        A[k+1:]=(A[k+1:]-A[k+1:,j:j+1]*A[k])%5
        k+=1
        if k==len(A):break
    return k
rng=np.random.default_rng(591317)
for r in (6,7):
    n=5**r
    w=5**np.arange(r,dtype=np.int32)
    V=(np.arange(n)[:,None]//w%5).astype(np.int16)
    pivot=V[np.arange(n),np.argmax(V!=0,axis=1)]
    index=((V*inv[pivot,None])%5)@w
    dirs=np.flatnonzero(index==np.arange(n))[1:]
    s=9-r
    coeff=np.array(list(product(range(5),repeat=s))[1:],dtype=np.int16)
    for tips in range(r-2):
        worst=None; h=Counter(); trials=0
        while sum(h.values())<16 and trials<6000:
            trials+=1
            X=np.zeros((s,r),dtype=np.int16)
            X[:,tips:]=rng.integers(0,5,(s,r-tips))
            G=np.column_stack(((X.sum(axis=1)-1)%5,-X,np.eye(s,dtype=np.int16)))%5
            v=coeff@G%5
            if (v.sum(axis=1)==5).any():continue
            F=np.vstack((np.zeros((1,r),dtype=np.int16),np.eye(r,dtype=np.int16),X))
            # Deficient matching iff a nonzero affine relation has opposite
            # coefficients at both endpoints of every pair.
            deficient=((v[:,M[:,:,0]]+v[:,M[:,:,1]])%5==0).all(axis=2).any(axis=0)
            E=(F[M[~deficient,:,0]]-F[M[~deficient,:,1]])%5
            assert len(E) and rk(E[0])==5
            hit=np.zeros(n,dtype=bool)
            for k in range(0,len(E),80):
                ids=((coef@E[k:k+80])%5)@w
                hit[index[ids]]=True
            holes=dirs[~hit[dirs]]
            nh=len(holes); h[nh]+=1
            if worst is None or nh>worst[0]:
                worst=(nh,rk(V[holes]),len(E),X.tolist(),V[holes[:4]].tolist())
        print("rank",r,"private axes",tips,"projective holes in full matching union",
              sorted(h.items()),"worst (#directions, span rank, eligible, extra full sites, first holes)",
              worst,flush=True)
```
