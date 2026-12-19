```python
from itertools import combinations
from math import isqrt

# Bound the long-arm gap for every cap of bounded maximum degree, with
# no restrictions on its order, BFS width, or cycle rank. Compare G to
# the geodesic P from the arm tip to a farthest cap vertex. An off-path
# vertex has at most three neighbors on P, in three consecutive positions.
N, Q = 384, 1 << 64
W = [0] + [isqrt(Q*Q//p) for p in range(1,N*N+1)]
U = [0] + [w + (w*w*p != Q*Q) for p,w in enumerate(W[1:],1)]
base = 2*W[2] - 3*Q//2  # lower bound for Q*(R(P)-ceil(|E(P)|/2))

# At a path vertex with q outside neighbors, charge its possible path
# edge losses equally to its q crossing edges. Replacing both ends of
# a path edge costs at most the sum of replacing each end separately.
# These are the old degrees of the neighbors along P. The arm has L>=2,
# so no outside neighbor meets the tip or its immediate neighbor.
types = ((2,2),(1,2),(2,))  # interior, next to far end, far end
patterns = {t:set() for t in range(4)}
for triple in ((0,0,0),(0,0,1),(0,1,2)):
    for t in range(4):
        patterns[t].update(combinations(triple,t))

def charge(d,j,q):
    nb = types[j]
    h = len(nb)
    loss = sum(U[h*b]-W[(h+q)*b] for b in nb)
    return W[d*(h+q)] - (loss+q-1)//q

# A crossing edge at an off-path vertex of degree d earns its actual
# weight minus this charge. Internal off-path edges are shared equally
# between their ends, yielding >= 1/(2 sqrt(d*Delta)) per incidence.
mins = [[None]*3 for _ in range(N+1)]
passed, results = [], {}
for Delta in range(3,N+1):
    for d in range(1,Delta+1):
        for j,nb in enumerate(types):
            qmax = Delta-len(nb)
            if mins[d][j] is None:
                mins[d][j] = min(charge(d,j,q) for q in range(1,qmax+1))
            else:
                mins[d][j] = min(mins[d][j],charge(d,j,qmax))
    unit, witness = None, None
    for d in range(1,Delta+1):
        for t in range(min(d,3)+1):
            cross,pat = min((sum(mins[d][j] for j in p),p) for p in patterns[t])
            b = cross + (d-t)*W[d*Delta]//2
            if unit is None or b<unit:
                unit,witness = b,(d,t,pat)
    # If k vertices lie outside P then Delta<=k+2, for path and off-path
    # vertices alike. Since Delta>=3 this also ensures P is nonspanning.
    gap = base + (Delta-2)*unit if unit>=0 else None
    if gap is not None and gap>0:
        passed.append(Delta)
    results[Delta] = unit,gap,witness

runs = []
for D in passed:
    if runs and runs[-1][1]==D-1:
        runs[-1][1]=D
    else:
        runs.append([D,D])
print("certified maximum-degree ranges (long arms, all cycle ranks):",runs)
for D in sorted(({3,4,8,16,32,64,96,128,192,256,N}
                 |{x+i for a,b in runs for x in (a,b) for i in (-1,0,1)})
                & results.keys()):
    u,g,w = results[D]
    print("Delta",D,"off-path credit lower numerator",u,
          "gap lower numerator",g,"common denominator",Q,"limiting type",w)
```
