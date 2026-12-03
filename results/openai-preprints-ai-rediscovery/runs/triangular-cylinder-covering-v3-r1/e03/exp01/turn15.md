```python
import itertools as it, math, time
from collections import Counter
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Can a piecewise constant density exclude even arbitrary bases for the nine
# directions? Instead of maximizing its mass, fix the exact sharp edge mass
# and minimize the largest midpoint load. Symmetry permits much finer meshes.
def model(n):
    cells={}
    mass=[]
    for a,b,c in it.combinations_with_replacement(range(n),3):
        for s in (1,2,3):
            d=n-s-a-b-c
            if d<c: continue
            key=(a,b,c,d)
            cells[key]=len(mass)
            size=24//math.prod(math.factorial(k) for k in Counter(key).values())
            mass.append(size*(4 if s==2 else 1))
    assert sum(mass)==n**3
    rows=[]; cols=[]; vals=[]; midpoint=[]
    def add(es,mid):
        if not es:return
        counts=Counter(cells[tuple(sorted(e))] for e in es)
        row=len(midpoint); midpoint.append(mid)
        for j,k in counts.items():
            rows.append(row); cols.append(j); vals.append(k)
    for a in range(n):
        for b in range(a,n-a):
            for h in range(3):
                R=n-a-b-h
                add([(a,b,t,R-1-t) for t in range(R)],False)
    for u in range(n):
        for v in range(min(u,n-1-u)+1):
            add([((t+u)//2,(t-u)//2,(n-t+v-1)//2,(n-t-v-1)//2)
                 for t in range(u,n-v)],True)
    A=sparse.coo_matrix((vals,(rows,cols)),shape=(len(midpoint),len(mass))).tocsr()
    return A,np.array(mass),np.array(midpoint)
start=time.monotonic()
for n in (6,8,10,12,16,20,24,28,32,36,40,44,48,56,64,80):
    A,m,mid=model(n)
    # Variables are density/(4n); upper edge loads 1, total mass condition
    # m·x=3n²/2. Target midpoint multiplier sqrt(2).
    B=sparse.hstack([A,-mid.astype(int)[:,None]],format="csr")
    r=linprog(np.r_[np.zeros(len(m)),1.],A_ub=B,b_ub=(~mid).astype(int),
              A_eq=sparse.csr_matrix(np.r_[m,0][None,:]),b_eq=[1.5*n*n],
              bounds=(0,None),method="highs",options={"time_limit":22})
    print("n",n,"shape",A.shape,"required multiplier",r.fun if r.success else r.message,
          "density max",round(4*n*max(r.x[:-1]),4) if r.success else None,
          "sec",round(time.monotonic()-start,1),flush=True)
    if r.success and r.fun<math.sqrt(2)-1e-8: break
    if time.monotonic()-start>120: break
```
