```python
import numpy as np
from itertools import combinations_with_replacement, permutations
from collections import defaultdict
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

# In the previous face LP, unit mass at a=1/2 and zero moment force TWO
# units at a=1/4, which has capacity one. This is a grid atom artifact.
# Use midpoint cells: a=(i+1/2)/(n+3/2), so triples still sum to one.
def face(n):
    N=n+1.5
    m=int(N/2-.5)
    orb=[v for v in combinations_with_replacement(range(n+1),3) if sum(v)==n]
    h=len(orb)
    den=lil_matrix((n+1,h+1))
    mom=lil_matrix((n+1,h+1))
    for j,v in enumerate(orb):
        for a,b,c in permutations(v):
            den[a,j]+=1/6
            mom[a,j]+=(b-c)**2/(6*N**2)
    den=den.tocsr(); mom=mom.tocsr()
    from scipy.sparse import vstack
    cur=(mom[:m-1]-2*mom[1:m]+mom[2:m+1]).tolil()
    cur[:,h]=3/N**2
    for endcap in [0.125,2/N,0.5/N]:
        U=vstack([den[m+1:],cur,mom[0],mom[m]]).tocsr()
        u=np.r_[np.ones(n-m),np.zeros(m-1),1/16+2/N,endcap]
        r=linprog(np.r_[np.zeros(h),-1],A_eq=den[:m+1],b_eq=np.ones(m+1),
                  A_ub=U,b_ub=u,bounds=[(0,None)]*h+[(None,None)],method='highs')
        print(n,endcap,r.message if not r.success else
              (round(r.x[-1],5),np.round((mom@r.x)[[0,m//4,m//2,3*m//4,m]],5)),flush=True)
for n in [32,64,96,128]:
    face(n)
```
