```python
from itertools import permutations, product, combinations
from collections import Counter
from fractions import Fraction
from math import gcd
import numpy as np

# Cover the continuous weight simplex of the seven-cycle support, using
# its actual chi=4 and thus the stronger density cutoff 16/27.
k = 7
B = np.array([[int((i-j) % 7 not in (0,1,6)) for j in range(k)] for i in range(k)])
ij = list(combinations(range(k),2))
ii,jj = np.array(ij).T
parts = [c for c in product(range(3),repeat=k) if c[0] == 0
         and all(c[i] <= 1+max(c[:i]) for i in range(1,k))]
C = np.array([[7 if B[i,j] and c[i]==c[j] else
               -1 if not B[i,j] and c[i]!=c[j] else 0 for i,j in ij] for c in parts])
assert C.shape == (365,21)
T = 27*B-16
D = 9*B-4
a,b = np.triu_indices(k)
edges_a,edges_b = np.triu_indices(k,1)
stats = Counter()
worst_depth = 0
left = []
witness = None

def check(V, depth):
    global worst_depth,witness
    worst_depth = max(worst_depth,depth)
    stats["nodes"] += 1
    mass = V.sum(axis=1)
    if np.any((V@D).max(axis=0) <= 0):
        stats["degree"] += 1
        return
    if np.max(V@T@V.T) <= 0:
        stats["density"] += 1
        return
    # Eliminate partitions on the diagonals before checking mixed coefficients.
    diag = C @ (V[:,ii]*V[:,jj]).T
    cand = np.where(diag.max(axis=1) <= 0)[0]
    if len(cand):
        cross = (V[a[:,None],ii]*V[b[:,None],jj] + V[b[:,None],ii]*V[a[:,None],jj])
        if np.any((C[cand] @ cross.T).max(axis=1) <= 0):
            stats["partition"] += 1
            return
    for v in [*V,V.sum(axis=0)]:
        if np.min(v)>0 and np.min(D@v)>0 and v@T@v>0 and np.min(C@(v[ii]*v[jj]))>0:
            witness = v.copy()
            return
    if depth >= 15 or stats["nodes"] >= 100000:
        stats["uncovered"] += 1
        if len(left)<3:
            left.append(V.tolist())
        return
    # Floating point only chooses a subdivision edge. Its midpoint and both
    # child cones are exact; a positive integer ray represents v/sum(v).
    U = V / mass[:,None]
    h = np.argmax(((U[edges_a]-U[edges_b])**2).sum(axis=1))
    i,j = edges_a[h],edges_b[h]
    g = gcd(int(mass[i]),int(mass[j]))
    mid = (mass[j]//g)*V[i] + (mass[i]//g)*V[j]
    mid //= np.gcd.reduce(mid)
    assert mid.sum() <= 420*2**(depth+1)
    for endpoint in (i,j):
        child = V.copy()
        child[endpoint] = mid
        check(child,depth+1)
        if witness is not None:
            return

roots = 0
for tail in permutations(range(1,7)):
    if tail[0] > 7-tail[0]:
        continue
    order = [0,*tail]
    V = np.eye(7,dtype=np.int64)[order].cumsum(axis=0)
    roots += 1
    check(V,0)
    if witness is not None or stats["nodes"] >= 100000:
        break
print("Cycle ordered simplices processed out of 360:",roots)
print("Certificate tree:",dict(stats),"max depth",worst_depth)
print("First remaining simplex:",left[:1])
if witness is not None:
    v = witness
    n = int(v.sum())
    print("Failure even with actual chi:",list(map(int,v)),"density",Fraction(int(v@B@v),n*n),
          "min degree",Fraction(int(min(B@v)),n),"min 7M-X",int(min(C@(v[ii]*v[jj]))))
```

