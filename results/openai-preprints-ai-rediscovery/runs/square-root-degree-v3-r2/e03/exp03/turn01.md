```python
import itertools, math
from collections import Counter
import numpy as np

n, N, D = 7, 128, 8
bits = np.array([[(s >> i) & 1 for i in range(n)] for s in range(N)], dtype=np.int64)
X = 1 - 2*bits
W = 1 - 2*((bits @ bits.T) % 2)
ids = np.arange(N)
ix = ids[:,None] ^ ids
wt = bits.sum(axis=1)
# Coordinates in the basis e_root, e_i + e_root (i != root).
kernels = [2**(7-wt)]
for i in range(7):
    kernels.append(2**(7-(wt - bits[:,i] + wt%2)))
kernels = np.stack(kernels)
cap = np.sort(kernels[0])[::-1]
counts = Counter()
samples = {}
for h0 in itertools.combinations_with_replacement(range(1,D+1),n):
    h = np.array(h0)
    l = h-1
    m = X@h
    a = np.abs(m)
    budget = int(a.sum()-N*D)
    if budget <= 0:
        counts["Eabs"] += 1
        continue
    allowed = (bits@(l*l) <= D*D)
    if wt[allowed].max() <= 3:
        counts["degree <= 3 (prior exclusion)"] += 1
        continue
    g = np.where(m>=0,1,-1)
    w = (W@g)*(~allowed)
    # Strict budget: k flips require at least twice the k smallest margins.
    k = int(np.count_nonzero(2*np.cumsum(np.sort(a)) < budget))
    v = w*w
    single = int(np.abs(w).max()) > 2*k
    pars = int(v.sum()) > 4*N*k
    thresh = k**4 << 41
    upper = int(cap @ np.sort(v)[::-1])
    if upper**3 <= thresh:
        status = "impossible for ANY shift/basis"
    else:
        vals = kernels @ v[ix]
        i,t = np.unravel_index(vals.argmax(),vals.shape)
        q = int(vals[i,t])
        status = "BB closes" if q**3 > thresh else "basis search inconclusive"
        if status=="BB closes":
            samples.setdefault((status,single,pars),(h0,k,int(i),int(t),q))
    counts[(status,single,pars)] += 1
    samples.setdefault((status,single,pars),(h0,k))
print("sorted eighth-grid boxes", math.comb(D+n-1,n))
for a,b in counts.items():
    print(a,b,samples.get(a))
```
