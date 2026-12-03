```python
import itertools, math
from collections import Counter
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

V = np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])
def symmetric(n):
    k=np.array(list(itertools.product(range(-n,n),repeat=3)))
    k=k[np.all(k@V.T+np.minimum(V,0).sum(axis=1)>=-n,axis=1)]
    t=2*k+1
    key=np.c_[np.sort(abs(t),axis=1),np.sign(t.prod(axis=1))]
    orb,inv,count=np.unique(key,axis=0,return_inverse=True,return_counts=True)
    mats=[]
    for d in [(1,0,0),(0,1,1)]:
        lines,li=np.unique(np.cross(k,d),axis=0,return_inverse=True)
        M=sparse.csr_matrix((np.ones(len(k)),(li,inv)),shape=(len(lines),len(orb)))
        rows=set()
        for row in M:
            rows.add(tuple(zip(row.indices.tolist(),row.data.tolist())))
        R=sorted(rows)
        mats.append(sparse.csr_matrix(([v for r in R for j,v in r],([i for i,r in enumerate(R) for j,v in r],[j for r in R for j,v in r])),shape=(len(R),len(orb))))
    return orb,count,mats
for n in [3,4,5,6,7,8,10,12,16,20,24]:
    orb,count,(C,E)=symmetric(n)
    M=sparse.vstack([sparse.hstack([C,-np.ones((C.shape[0],1))]),sparse.hstack([E,np.zeros((E.shape[0],1))])])
    r=linprog(np.r_[np.zeros(len(orb)),1.],A_ub=M,b_ub=np.r_[np.zeros(C.shape[0]),np.ones(E.shape[0])],A_eq=np.r_[count,0.][None,:],b_eq=[2*(n-1)**2],bounds=(0,None),method='highs')
    print(n,len(orb),C.shape[0],E.shape[0],"min coord cap at edge-cover target",r.fun if r.success else r.message,flush=True)
    if n==8 and r.success:
        from fractions import Fraction
        from collections import defaultdict
        by=defaultdict(list)
        for o,w in zip(orb,r.x[:-1]):
            by[(o[2],o[3])].append((tuple(o[:2]),str(Fraction(float(w)).limit_denominator(10000))))
        for j in sorted(by): print(j,by[j])
```
