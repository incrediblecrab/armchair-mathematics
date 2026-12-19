```python
from collections import Counter
from itertools import combinations_with_replacement
from math import ceil, isqrt

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# In a minimum-edge failure, distinct pendant paths have distinct roots:
# if two share a root, removing the tip of the shorter does not lower
# radius. Every other vertex that could have used the removed tip as a
# farthest vertex can use the other tip instead (including vertices of
# the longer path, whose eccentricity is also witnessed toward the core
# unless its tip was strictly closer to the core than the shorter tip).
# More directly, here both paths have length <=2, and the cyclic side
# has height >= the shorter path: otherwise the bridge reduction replaces
# that cyclic side by a path. Thus each root has at most one pendant.
#
# Bound H=n-2R in this reduced class. Any spanning tree retaining the
# star of a degree-q vertex has at least q leaves. Hence H<=q suffices:
# 2*rad <= diam(T)+1 <= n-q+2.
#
# For every core vertex enumerate its degree d, the multiset E of its
# core neighbor degrees, and pendant length t in {0,1,2}. If all leaf
# tips are removed, the sum of the following lower bounds g on the gains
# when reattaching them is <1 in a minimal failure. Other core neighbors
# have current degree at least max(2,e-1), regardless of attachment order.
#
# Use positive nonbridge deletion costs as local inequalities. Find
# nonnegative multipliers W_de and antisymmetric transfers Z_de such that
# at every vertex
#   2 H_local + sum_edges [W_de (2 delta_endpoint) + Z_de] <= 2 K g.
# Here H_local counts half of each core edge and all of the pendant path.
# Transfers cancel, and delta_endpoint allocates half the removed weight
# to each endpoint. Therefore H <= K sum g < K. The optimizer only
# proposes multipliers; every reported bound is checked by integers.

S = 10**6
D = 10**6

def run(q):
    ds = range(2, q+1)
    pairs = list(combinations_with_replacement(ds, 2))
    w = {ab:j for j,ab in enumerate(pairs)}
    z = {ab:j for j,ab in enumerate((p for p in pairs if p[0]!=p[1]), len(w))}
    ki = len(w)+len(z)
    a = [0]+[isqrt(S*S//i) for i in range(1, q+1)]
    b = [0]+[v+int(i*v*v!=S*S) for i,v in enumerate(a[1:], 1)]

    def diffsq(i,j):
        return max(b[i]-a[j], b[j]-a[i])**2

    values, cols, starts, targets = [], [], [0], []
    for d in ds:
        A = b[d-1]-a[d]
        for t in (0,1,2):
            c = d-int(t>0)
            if c < 2:
                continue
            for E in combinations_with_replacement(ds,c):
                counts = Counter(E)
                T = sum(b[e] for e in E) + (b[t] if t else 0)
                h = sum(k*diffsq(d,e) for e,k in counts.items())
                g = 0
                if t == 1:
                    h += 2*diffsq(d,1)
                    g = S*a[d] - A*sum(b[max(2,e-1)] for e in E)
                elif t == 2:
                    h += 2*(diff_sq_21+diffsq(d,2))
                    g = S*a[2] - (S-a[2])*b[d]
                assert t==0 or g>0
                for e,k in counts.items():
                    pair = tuple(sorted((d,e)))
                    v = k*(2*A*(T-b[e])-a[d]*a[e])
                    cols.append(w[pair]); values.append(v)
                    if d!=e:
                        cols.append(z[pair])
                        values.append(k*S*S*(1 if d<e else -1))
                if g:
                    cols.append(ki); values.append(-2*g)
                starts.append(len(values))
                targets.append(-h)

    Aint = csr_matrix((np.array(values,dtype=np.int64), cols, starts),
                      shape=(len(targets),ki+1))
    obj = np.zeros(ki+1); obj[-1] = 1
    sol = linprog(obj, A_ub=Aint.astype(float)/(S*S),
                  b_ub=np.asarray(targets)/(S*S)-1e-4,
                  bounds=[(0,None)]*len(w)+[(None,None)]*len(z)+[(0,None)],
                  method="highs")
    assert sol.success, sol.message
    v = [round(D*x) for x in sol.x]
    assert all(x>=0 for x in v[:len(w)])
    K1000 = ceil(sol.x[-1]*1000)+1
    v[-1] = K1000*(D//1000)
    worst = max(sum(values[i]*v[cols[i]] for i in range(starts[j], starts[j+1]))
                - D*y for j,y in enumerate(targets))
    assert worst <= 0, (q,worst)
    print("q =",q,"| types =",len(targets),"| certified H <",f"{K1000}/1000",
          "| H <= q certifies safety:", K1000<=1000*q, flush=True)

i2 = isqrt(S*S//2)
diff_sq_21 = (S-i2)**2
for q in range(5,9):
    run(q)
```
