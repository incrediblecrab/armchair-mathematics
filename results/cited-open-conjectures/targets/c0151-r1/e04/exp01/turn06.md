```python
from itertools import product, combinations
from collections import Counter
import numpy as np
import sympy as sp

E = [(0,1),(0,4),(1,2),(2,3),(2,5),(3,6),(4,5),(5,6)]
w = np.array([4,4,5,1,2,8,5,1], dtype=np.int64)
B = np.array([[int(set(e).isdisjoint(f)) for f in E] for e in E])
n = int(w.sum())
nonedges = (n*(n-1)-int(w@B@w))//2
V = 3*w + np.eye(8, dtype=np.int64)  # all row sums are 91
i,j = np.triu_indices(8,1)
mins = {}
best_M = 10**9
for c in product(range(3),repeat=8):
    if c[0] or any(c[h] > 1+max(c[:h]) for h in range(1,8)):
        continue
    c = np.array(c)
    same = c[:,None] == c
    Q = np.where(same, 7*B, B-1)
    score = int(w@Q@w)//2
    best_M = min(best_M, int((w[i]*w[j]*B[i,j]*same[i,j]).sum()))
    mins[score] = mins.get(score,0)+1
    mixed = int((V@Q@V.T).min())
    if sum(mins.values()) == 1 or mixed < min_mixed:
        min_mixed = mixed
print("Cell partitions:",sum(mins.values()),"minimum 7M-X:",min(mins),
      "attainers:",mins[min(mins)],"minimum M:",best_M)
print("On conv{(3w+e_i)/91}: min 9 degree minus 4 mass:",int((V@(9*B-4)).min()),
      "min mixed 27*density minus 16*mass product:",int((V@(27*B-16)@V.T).min()),
      "min mixed twice partition score over all partitions:",min_mixed)

# Check whether splitting individual independent cells among parts could rescue
# this particular blow-up. For every vertex partition, 7M-X = 6M + sum C(n_h,2) - nonedges.
order = [5,2,6,0,1,4,3,7]
sizes = list(map(int,w[order]))
adj = B[np.ix_(order,order)].tolist()
choices = [[(a,b,s-a-b) for a in range(s+1) for b in range(s-a+1)] for s in sizes]
floor_pairs = 3*(10*9//2)
best = min(mins)
seen = Counter()
def visit(t, assigned, costs, internal, loads):
    global best
    lower = internal + sum(sizes[u]*min(costs[u]) for u in range(t,8))
    if 6*lower + floor_pairs - nonedges > best:
        return
    if t == 8:
        s = 6*internal + sum(h*(h-1)//2 for h in loads)-nonedges
        if s <= best:
            best = s
            seen[s] += 1
        return
    for z in choices[t]:
        if t==0 and not z[0]>=z[1]>=z[2]:
            continue
        extra = sum(a*b for a,b in zip(z,costs[t]))
        if 6*(internal+extra)+floor_pairs-nonedges > best:
            continue
        nc = [tuple(a+b for a,b in zip(row,z)) if adj[t][u] else row
              for u,row in enumerate(costs)]
        visit(t+1,assigned+[z],nc,internal+extra,tuple(a+b for a,b in zip(loads,z)))
visit(0,[],[(0,0,0)]*8,0,(0,0,0))
print("Minimum 7M-X even allowing split cells:",best,"nonedges:",nonedges)

p = (sp.Matrix(B.tolist())*sp.diag(*map(int,w))).charpoly().as_poly()
R = sp.Rational
isolators = [(-10,-9),(-9,-8),(-6,-5),(-1,0)] + [
    (R(a,1000),R(a+1,1000)) for a in (1476,1978,2976,18007)]
assert p.degree() == len(isolators) and all(p.eval(a)*p.eval(b)<0 for a,b in isolators)
lo = sum(a*a for a,b in isolators if a>0)
hi = sum(b*b for a,b in isolators if a>0)
print("Certified s+ strictly between:",lo,hi,"target:",4*n*n//9,
      "quotient polynomial:",sp.factor(p.as_expr()))
```
