```python
from itertools import product
from collections import Counter
import numpy as np

# Independent indexed-subsequence check on one explicit r=7 seed.
rows = [(0,0),(0,0),(1,0),(2,0),(2,0),(2,1),(2,2)]
U = np.array(rows)
r, D = 7, 15
I = np.eye(r, dtype=int)
B = (U @ U.T - I) % 3
w = (1 + U[:,0]) % 3
P = np.zeros((D+1,) + (3,)*r, dtype=np.int64)
zero = (0,)*r
P[(0,)+zero] = 1
for col in np.vstack((I,I,B.T,B.T)):
    P[1:] += np.roll(P[:-1], tuple(col), axis=tuple(range(1,r+1)))
unmarked = int(P[(D,)+zero])
marked = int(P[(D-1,)+tuple((-w)%3)])
assert unmarked + marked == 23268
print("r=7 direct indexed counts (unmarked,marked,total):",
      unmarked, marked, unmarked+marked)

# Normalize ONLY the A=0 unmarked deviation equations, not U or B:
# an affine map v -> L*v+c preserves sum(d*v)=sum(v) when sum(d)=1
# and r=1 mod 3. Preserve horizontal lines, send two active values to
# (0,0),(0,1); the third level has y=2. If three levels are active,
# a nonzero x-coordinate on the third can be scaled to 1.
# Check every canonical shape and bound how many exceptional sites
# (x_i+j_i != 2) suffice, using min-plus DP rather than indexed counts.
def costs(n, nonvanishing):
    p = {0:0}
    for i in range(n):
        step = 1 if i < nonvanishing else 2
        q = {}
        for a,c in p.items():
            for d in (-step,0,step):
                q[a+d] = min(q.get(a+d,99),c+int(d!=0))
        p = q
    return p

def active_cost(n, two):
    # Fix the representative's status; guarantee the cost regardless
    # of the other n-1 affine forms. With two independent representatives
    # their statuses may be chosen separately after fixing desired d.
    options = (False,True) if two else (True,)
    p = {}
    for on in options:
        tables = [costs(n,k) for k in
                  (range(1,n+1) if on else range(n))]
        for d in set.intersection(*(set(tab) for tab in tables)):
            p[d] = min(p.get(d,99),max(tab[d] for tab in tables))
    return p

def check(groups):
    t = tuple(sum(n*v[i] for v,n,p in groups)%3 for i in (0,1))
    P = {(0,0,0):0}
    for (x,y),n,tab in groups:
        Q = {}
        for (s,a,b),c in P.items():
            for d,z in tab.items():
                key = (s+d,(a+d*x)%3,(b+d*y)%3)
                Q[key] = min(Q.get(key,99),c+z)
        P = Q
    return P.get((1,*t),99)

hist = {2:Counter(),3:Counter()}
for ms in product(range(1,4),repeat=2):
    base = [(v,n,active_cost(n,True)) for v,n in zip(((0,0),(0,1)),ms)]
    for ns in product(range(3),repeat=3):
        if (sum(ms)+sum(ns))%3 == 1:
            groups = base+[((x,2),n,costs(n,0)) for x,n in enumerate(ns)]
            hist[2][check(groups)] += 1
for x in (0,1):
    for ns in product(range(1,4),repeat=3):
        if sum(ns)%3 == 1:
            groups = [(v,n,active_cost(n,False))
                      for v,n in zip(((0,0),(0,1),(x,2)),ns)]
            hist[3][check(groups)] += 1
print("A=0 canonical geometries by sufficient exceptional-site count:",
      {k:dict(sorted(v.items())) for k,v in hist.items()})
assert sum(hist[2].values()) == 81 and sum(hist[3].values()) == 18
assert 99 not in hist[2] and 99 not in hist[3]
```
