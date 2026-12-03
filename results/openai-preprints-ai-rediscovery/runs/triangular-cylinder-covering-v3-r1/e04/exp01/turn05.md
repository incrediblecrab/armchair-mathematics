```python
from itertools import permutations, combinations_with_replacement
from collections import defaultdict
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def dual(n):
    N=n+2
    orb=[v for v in combinations_with_replacement(range(n+1),4) if sum(v)==n]
    pts=[(i,j) for i in range(n//2+1) for j in range(i,n//2-i+1)]
    idx={p:i for i,p in enumerate(pts)}
    H=len(orb)
    den=lil_matrix((len(pts),H+1)); mom=den.copy()
    for o,v in enumerate(orb):
        for i,j,k,l in permutations(v):
            if (i,j) in idx:
                p=idx[i,j]
                den[p,o]+=1/24
                mom[p,o]+=(k-l)**2/24
    den=den.tocsr();mom=mom.tocsr()
    rows=[];names=[]
    for p,(i,j) in enumerate(pts):
        for a,b in [(1,-1),(1,0),(0,1),(1,1),(2,1),(2,-1),(1,2),(1,-2)]:
            k=tuple(sorted((i+a,j+b))); l=tuple(sorted((i-a,j-b)))
            if k not in idx or l not in idx:continue
            R=(mom[idx[k]]+mom[idx[l]]-2*mom[p]).tolil()
            R[0,H]=2*(a+b)**2+(a-b)**2
            names.append((i,j,a,b));rows.append(R.tocsr())
    from scipy.sparse import vstack
    A=vstack(rows).tocsr()
    res=linprog(np.r_[np.zeros(H),-1],A_eq=den,b_eq=np.ones(len(pts)),
        A_ub=A,b_ub=np.zeros(A.shape[0]),bounds=[(0,None)]*H+[(None,None)],method='highs')
    print(n,res.message)
    if not res.success:return
    q=lambda x: str(Q(x).limit_denominator(100000))
    print("gamma",q(res.x[-1]))
    print("saturation prices:",[(p,q(v)) for p,v in zip(pts,res.eqlin.marginals) if abs(v)>1e-8])
    print("curvature prices:",[(p,q(v)) for p,v in zip(names,res.ineqlin.marginals) if abs(v)>1e-8])
    print("excluded orbits:",[(o,q(v)) for o,v in zip(orb,res.lower.marginals) if abs(v)>1e-8][:40])
for n in [12,16,24]:dual(n)
```
