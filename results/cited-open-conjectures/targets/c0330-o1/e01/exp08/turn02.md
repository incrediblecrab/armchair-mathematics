```python
from itertools import combinations_with_replacement, product
from collections import Counter
import numpy as np

# Include boundary cases: an empty endpoint cell removes its repair constraint.
x, y = np.meshgrid(np.arange(25), np.arange(25), indexing="ij")
counts = Counter()
best = {}
tight_m = Counter()
for pairs in combinations_with_replacement(product(range(6), repeat=2), 4):
    a, b = zip(*pairs)
    A, B = sum(a), sum(b)
    d0 = sum(u*v for u, v in pairs)
    D = x*A + y*B + d0
    n = x+y+A+B
    cap = n-3  # every admissible k requires n-s >= 3
    if A:
        q = max(v for u, v in pairs if u)
        cap = np.where(x > 0, np.minimum(cap, np.maximum(y, B-q)), cap)
    if B:
        p = max(u for u, v in pairs if v)
        cap = np.where(y > 0, np.minimum(cap, np.maximum(x, A-p)), cap)
    active = [max(u,v) for u,v in pairs if u*v]
    if active:
        cap = np.minimum(cap, sum(map(max, pairs))-max(active))
    m = n-cap
    # Lower bound on conjectured missing edges for EVERY allowed (s,k).
    # At m=3,4 use exact path values; thereafter sat(m,P_k) <= m-1.
    # This piecewise bound increases with m, so taking s=cap is safe.
    bound = np.where(m == 3, 2, np.where(m == 4, 4, (m-1)*(m-2)//2))
    gap = bound-D
    positive = (x > 0) & (y > 0) & (min(a+b) > 0)
    for label, region in (("twelve", positive), ("boundary", ~positive)):
        counts[label,"templates"] += int(region.sum())
        ok = region & (D > 0) & (cap >= 4)
        counts[label,"eligible"] += int(ok.sum())
        counts[label,"strict_surplus"] += int(np.count_nonzero(ok & (gap < 0)))
        if np.any(ok):
            i,j = np.unravel_index(np.where(ok,gap,10**9).argmin(), gap.shape)
            rec = (int(gap[i,j]), int(x[i,j]), int(y[i,j]), pairs,
                   int(cap[i,j]), int(m[i,j]), int(D[i,j]))
            if label not in best or rec < best[label]:
                best[label] = rec
        eq = ok & (gap == 0)
        if np.any(eq):
            vals, ns = np.unique(m[eq], return_counts=True)
            tight_m.update({(label,int(v)):int(t) for v,t in zip(vals,ns)})
print("counts:", dict(sorted(counts.items())))
print("minimum (gap,x,y,pairs,s_cap,m,D):", best)
print("zero-gap counts by m:", dict(sorted(tight_m.items())))
```
