```python
from itertools import product
import numpy as np
from scipy import sparse
from scipy.optimize import milp, Bounds, LinearConstraint

V = ((3,1),(-3,-1),(1,-3),(-1,3))
cells = [(k,x,y) for k in (1,2,3) for x in range(-2*(4-k),2*(4-k)) for y in range(-2*k,2*k)]
# Enforce quarter-turn symmetry (paired with swapping levels 1 and 3).
def rot(p):
    k,x,y = p
    return (4-k,-1-y,x)
def orb(p):
    return min(p,rot(p),rot(rot(p)),rot(rot(rot(p))))
reps = sorted(set(map(orb,cells)))
ids = {}; rows=[]; cols=[]
for k,x,y in cells:
    for j,(a,b) in enumerate(V):
        key = (j,x-(k-2)*a,y-(k-2)*b)
        rows.append(ids.setdefault(key,len(ids)))
        cols.append(reps.index(orb((k,x,y))))
A = sparse.coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(ids),len(reps))).tocsr()
# Among maximum packings prefer cells clustered near midheight and near the center.
c = np.array([-10000 - (k==2)*100 + (x+.5)**2+(y+.5)**2 for k,x,y in reps])
r=milp(c, integrality=np.ones(len(c)),bounds=Bounds(0,1),constraints=LinearConstraint(A,-np.inf,1))
S={p for p in cells if r.x[reps.index(orb(p))]>.5}
print(r.message, len(S), [sum(k==l for k,x,y in S) for l in (1,2,3)])
for k in (1,2,3):
    for y in reversed(range(-2*k,2*k)):
        print(''.join('#' if (k,x,y) in S else '.' for x in range(-2*(4-k),2*(4-k))))
    print()
```

