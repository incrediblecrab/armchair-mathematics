```python
import os
for key in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
import time
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix

p=1009
def wall_system(n):
    W=[(a,b,c) for a,b in combinations(range(n),2) for c in (a,b)]
    W += [w for a,b,c in combinations(range(n),3) for w in ((a,b,c),(a,c,b))]
    I={w:i for i,w in enumerate(W)}
    def terms(a,b,c):
        if a==b: return ()
        i,j=sorted((a,b)); s=1 if a<b else -1
        if c<i: return ((I[c,j,i],s),(I[c,i,j],-s))
        return ((I[i,j,c],s),)
    perms=list(permutations(range(n))); ix={a:i for i,a in enumerate(perms)}
    rows=[]; cols=[]; vals=[]; nr=0
    for t,P in enumerate(perms):
        for i in range(n-1):
            lo,hi=P[i:i+2]
            if lo>hi: continue
            t2=ix[P[:i]+(hi,lo)+P[i+2:]]
            for j,w in enumerate(W):
                if hi not in w: continue
                collapsed=terms(*(lo if x==hi else x for x in w))
                for h,sg in ((j,1),)+tuple((h,-sg) for h,sg in collapsed):
                    for z,sz in ((t,1),(t2,-1)):
                        rows.append(nr); cols.append(z*len(W)+h); vals.append(sg*sz)
                nr+=1
    return perms,coo_matrix((vals,(rows,cols)),shape=(nr,len(perms)*len(W)),dtype=np.int32).tocsr()

def sparse_solve(A):
    # Sparse row echelon, reverse permutation order, unit-normalized mod p.
    piv={}; inv=[0]+[pow(i,-1,p) for i in range(1,p)]
    for i in range(A.shape[0]):
        l,h=A.indptr[i:i+2]
        row={int(j):int(v)%p for j,v in zip(A.indices[l:h],A.data[l:h]) if v%p}
        while row:
            j=max(row)
            a=row[j]
            if j not in piv:
                piv[j]={k:v*inv[a]%p for k,v in row.items()}
                break
            for k,v in piv[j].items():
                t=(row.get(k,0)-a*v)%p
                if t: row[k]=t
                else: row.pop(k,None)
    free=sorted(set(range(A.shape[1]))-piv.keys())
    K=np.zeros((A.shape[1],len(free)),np.int32)
    K[free,np.arange(len(free))]=1
    for j in sorted(piv):
        r=piv[j]
        ix=np.array([k for k in r if k!=j],np.int32)
        K[j]=(-np.array([r[k] for k in ix],np.int64)@K[ix])%p
    K=(K+p//2)%p-p//2
    return K,max(map(len,piv.values())),sum(map(len,piv.values()))

def detmod(A):
    a=A.copy()%p; d=1
    for j in range(len(a)):
        v=np.flatnonzero(a[j:,j])
        if not len(v): return 0
        i=int(v[0])+j
        if i!=j: a[[i,j]]=a[[j,i]]; d=-d
        d=d*int(a[j,j])%p
        z=a[j,j:]*pow(int(a[j,j]),-1,p)%p
        a[j+1:,j:]=(a[j+1:,j:]-a[j+1:,j,None]*z)%p
    return d%p

for n in (4,5):
    t=time.monotonic()
    P,A=wall_system(n)
    K,width,nnz=sparse_solve(A)
    err=A@K
    print("n",n,"wall shape",A.shape,"nullity",K.shape[1],"largest signed coefficient",
          int(abs(K).max()),"integer residual max",int(abs(err).max()),
          "echelon max/total nnz",width,nnz,flush=True)
    u=2+3*np.arange(n); v=7
    X=u+v*np.array(P)
    weights=np.ones((len(P),len(P)),np.int64)
    for j,pi in enumerate(P):
        sums=np.cumsum(X[:,pi],axis=1)%p
        for h,i in enumerate(pi):
            weights[:,j]=weights[:,j]*X[:,i]*np.array([pow(int(x),-1,p) for x in sums[:,h]])%p
    print("scalar top evaluation determinant, lex permutations, u=2+3j,v=7:",
          detmod(weights),"elapsed",round(time.monotonic()-t,2),flush=True)
```
