```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

def cone_test(h, period, exhaustive):
    k = 4*h - 1
    d = (np.arange(k)[:,None] - np.arange(k)) % k
    A = ((h <= d) & (d <= k-h)).astype(np.int64)
    J = np.ones((k,k), dtype=np.int64)
    labels = np.arange(k) % period
    L = (labels[:,None] == np.arange(period)).astype(np.int64)
    kernels = []
    def add(name, numerator, denominator):
        # C = numerator/denominator is PSD. The coefficient matrix below
        # lower-bounds (4 n^2 - 9 s+) times denominator^2.
        M = 4 * denominator**2 * J - 9 * (denominator*A + numerator)**2
        kernels.append((name, L.T @ M @ L))
    add("zero", 0*J, 1)
    for T in combinations(range(k), 3):
        if not all(A[i,j] for i,j in combinations(T, 2)):
            continue
        U = A[:,T]
        degree = U.sum(axis=1)
        assert np.all((degree == 1) | (degree == 2))
        H = U @ (3*np.eye(3,dtype=np.int64)-1) @ U.T
        for t in (0,1,2,3,4):
            scale = np.where(degree == 2, 4, t)
            add(("triangle", T, t), H*scale[:,None]*scale, 48)
    names, mats = zip(*kernels)
    M = np.array(mats)
    if exhaustive:
        orders = (p for p in permutations(range(period)) if p[0] == 0
                  and p[1] < period-p[1])
    else:
        rng = np.random.default_rng(20261203)
        orders = ((0, *rng.permutation(np.arange(1,period))) for _ in range(500))
    counts = Counter()
    failures = []
    for p in orders:
        idx = list(p)
        # Sorted weights = nonnegative sums of leading-prefix indicators.
        # All pairwise prefix sums nonnegative is an exact cone certificate.
        B = M[:,idx,:][:,:,idx].cumsum(axis=1).cumsum(axis=2)
        yes = np.flatnonzero(B.min(axis=(1,2)) >= 0)
        if yes.size:
            counts["certified"] += 1
        else:
            counts["unresolved"] += 1
            if len(failures) < 3:
                failures.append(tuple(map(int,p)))
    print("h, period, exhaustive, cones, unresolved examples:", h, period,
          exhaustive, dict(counts), failures, flush=True)

cone_test(2, 7, True)
cone_test(4, 5, True)
cone_test(3, 11, False)
cone_test(4, 15, False)
```
