```python
from itertools import product
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# T = conv(e_0,...,e_3) in sum(lambda)=1; x=4*lambda.
# Physical density on an open cell of type k is w[k]/sqrt(2).
types = [(3,0,0,0),(2,1,0,0),(1,1,1,0),(2,0,0,0),(1,1,0,0),(1,0,0,0)]
def typ(k):
    return tuple(sorted(k, reverse=True))
vol = Counter()
for k in product(range(4), repeat=4):
    q = 4-sum(k)
    if 1 <= q <= 3:
        vol[typ(k)] += (1,4,1)[q-1]
v = np.array([vol[k] for k in types])
assert sum(v) == 64

rows = {}
def add(family, cells, label):
    counts = Counter(map(typ,cells))
    row = tuple(counts[k] for k in types)
    rows.setdefault((family,row),label)

# Edge: fixed x2,x3 have floors j,k. At an integer limit of
# x2+x3=j+k+l, keep those two floors for the one-sided value.
for j,k,l in product(range(4),range(4),range(3)):
    S = 4-j-k-l
    if S > 0:
        add("E", [(p,S-1-p,j,k) for p in range(S)], (j,k,l))

# Midpoint: swap within pairs so a=x1-x0,h=x3-x2 are nonnegative.
# t=x0 ranges from 0 to D/2, D=4-a-h. Chamber boundaries:
# a or h integer, or a+h or a-h even integer. All vertices integral.
# Count half-unit t segments at each vertex.
for a in range(5):
    for h in range(5-a):
        D = 4-a-h
        if D == 0:
            continue
        cells = []
        for r in range(D):
            t4 = 2*r+1
            s4 = 2*D-t4
            cells.append((t4//4,a+t4//4,s4//4,h+s4//4))
        add("M",cells,(a,h))

keys = list(rows)
A = np.array([row for family,row in keys])
b = np.array([4 if family=="E" else 4*np.sqrt(2) for family,row in keys])
res = linprog(-v,A_ub=A,b_ub=b,bounds=(0,None),method="highs")
assert res.success, res.message
print("types:",types,"relative volumes:",v)
print("maximum:",-res.fun,"target: 96","weights:",res.x)
for i,(family,row) in enumerate(keys):
    print(family,rows[keys[i]],row,"slack",round(res.slack[i],8),
          "dual",round(-res.ineqlin.marginals[i],8))
```
