```python
import itertools as it
from collections import Counter
import numpy as np

# A zero sum of length r*m using just the long axes modulo m lifts:
# multiply every count by n/m. If p divides n/m, all short coordinates
# disappear, and each long-axis count is still at most n-1.
def seed_census(m, p, r):
    X = np.array(list(it.product(range(m), repeat=r)), dtype=np.int16)
    stride = m**np.arange(r-1, -1, -1)
    def enc(a):
        return ((a % m) @ stride).astype(np.int16)
    add = enc(X[:,None,:] + X[None,:,:])
    mul = enc(X[:,None,:] * np.arange(m)[None,:,None])
    neglen = ((-X) % m).sum(axis=1)
    L = X.sum(axis=1)
    cols = np.flatnonzero(np.any(X % p, axis=1))
    choices = it.combinations(cols, r)
    perms = [(q, (-1)**sum(q[i]>q[j] for i in range(r) for j in range(i+1,r)))
             for q in it.permutations(range(r))]
    histogram, bad, total = Counter(), [], 0
    while batch := list(it.islice(choices, 2048)):
        C = np.array(batch)
        P = X[C] % p
        det = sum(sign * np.prod(P[:,np.arange(r),q], axis=1, dtype=np.int32)
                  for q,sign in perms)
        C = C[det % p != 0]
        if not len(C):
            continue
        total += len(C)
        Z = mul[C[:,0,None], X[:,0]]
        for j in range(1,r):
            Z = add[Z, mul[C[:,j,None], X[:,j]]]
        counts = (L + neglen[Z] == r*m).sum(axis=1)
        histogram.update({int(a):int(b) for a,b in zip(*np.unique(counts,return_counts=True))})
        if len(bad) < 4:
            bad.extend(X[c].tolist() for c in C[counts == 0][:4-len(bad)])
    print("m,p,r:",m,p,r,"unordered invertible column tuples:",total,
          "no pure-long seed:",histogram[0],"min/max #block witnesses:",min(histogram),max(histogram),
          "first exceptions:",bad,flush=True)
    return total

assert seed_census(4,2,3) == 14336
assert seed_census(3,3,4) == 1010880
```
