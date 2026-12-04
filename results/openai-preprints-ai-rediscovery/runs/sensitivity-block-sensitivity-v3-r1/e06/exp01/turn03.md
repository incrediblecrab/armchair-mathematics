```python
from pathlib import Path
src = r'''
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
from itertools import product
import numpy as np

def flow(p, integer=True):
    # A shift of one donor coordinate is classified by its exact numbers
    # of lost targets of each size, including all its lost singletons.
    keys=[]
    Q=5*sum(p)+p[0]-2*sum(k*m for k,m in enumerate(p,1))
    for k,n in enumerate(p,1):
        if k==1 or not n: continue
        limits=[m-int(k==j) for j,m in enumerate(p,1)]
        for L in product(*(range(min(Q+1,m)+1) for m in limits)):
            z=sum(L)
            if not 1<=z<=Q+1: continue
            if z==1 and any(L[k-1:]): continue
            if p[0]-L[0]+int(k==2)>5: continue
            keys.append((k,L))
    rows=[]; lo=[]; hi=[]
    def row(coeff,lower,upper):
        rows.append([coeff(k,L) for k,L in keys]);lo.append(lower);hi.append(upper)
    for k,n in enumerate(p,1):
        if k>1 and n: row(lambda j,L:int(j==k),k*n,k*n)
    for j,n in enumerate(p,1):
        if n: row(lambda k,L:L[j-1],0,(5-j)*n)
    A=coo_matrix(rows).tocsc()
    out=milp(np.zeros(len(keys)),integrality=np.full(len(keys),int(integer)),
        constraints=LinearConstraint(A,lo,hi),bounds=Bounds(0,np.inf),
        options={'time_limit':10})
    return out.status, ([(k,L,round(x)) for (k,L),x in zip(keys,out.x) if x>.9] if out.x is not None else [])
def profiles60():
    return [(a,d,e,h,26-a-d-e-h) for a in range(6)
        for d in range([22,20,18,16,13,10][a]+1)
        for e in range(27-a-d) for h in range(27-a-d-e)
        if a+2*d+3*e+4*h+5*(26-a-d-e-h)==60]
'''
Path('n60_flow3.py').write_text(src)
exec(src)
for p in profiles60():
    status,ls=flow(p)
    if status!=2: print(p,status,ls if p[1]==18-2*p[0] else '',flush=True)
```
