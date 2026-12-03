```python
import numpy as np
from itertools import combinations_with_replacement, permutations
from collections import defaultdict
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Face trace at lambda_0=0: normalize each short-coordinate marginal to da.
# Use an exact simplex lattice with the middle endpoint included.
def face(n):
    orb=[v for v in combinations_with_replacement(range(n+1),3) if sum(v)==n]
    m=n//2
    count=[defaultdict(float) for _ in range(n+1)]
    mom=[defaultdict(float) for _ in range(n+1)]
    for j,v in enumerate(orb):
        for a,b,c in permutations(v):
            count[a][j]+=1/6
            mom[a][j]+=(b-c)**2/(6*n*n)
    eq=[];be=[];ub=[];bu=[]
    for a in range(m+1):
        eq.append(count[a]);be.append(1.)
    for a in range(m+1,n+1):
        ub.append(count[a]);bu.append(1.)
    eq.append(mom[m]);be.append(0.)
    h=len(orb)
    for a in range(1,m):
        row=defaultdict(float)
        for k,r in [(a-1,1),(a,-2),(a+1,1)]:
            for j,f in mom[k].items():row[j]+=r*f
        row[h]=3/n**2
        ub.append(row);bu.append(0.)
    ub.append(mom[0]);bu.append(1/8)
    def mat(rows):
        r=[];c=[];v=[]
        for i,row in enumerate(rows):
            for j,x in row.items():r.append(i);c.append(j);v.append(x)
        return coo_matrix((v,(r,c)),shape=(len(rows),h+1)).tocsr()
    res=linprog([0]*h+[-1],A_eq=mat(eq),b_eq=be,A_ub=mat(ub),b_ub=bu,
                bounds=[(0,None)]*h+[(None,None)],method='highs')
    print(n,res.message, None if not res.success else (
          round(res.x[-1],5),[round(sum(res.x[j]*f for j,f in mom[a].items()),5)
                              for a in [0,m//4,m//2,3*m//4,m]]),flush=True)
for n in [32,64,96,128,160]:
    face(n)
```
