```python
from itertools import product, islice
from collections import Counter
from math import gcd
import numpy as np

# Index fibers by 4*j+i. Translate vertically by -4*a[0], so a[0]=0
# and h[4*j+i]=j+4*a[4*j+i]. This preserves every n-point sum.
def partial_patterns(m):
    n = 4*m
    for p in product(range(m+1), repeat=7):
        z = n-sum(p)
        if not 0 <= z <= m:
            continue
        k = p+(z,)
        if (k[1]+2*k[2]+3*k[3]+k[5]+2*k[6]+3*z) % 4:
            continue
        upper = sum(k[4:])
        if upper % 4 or not any(0 < t < m for t in k):
            continue
        yield k[1:]+(upper//4,)

def core_survivors(m):
    ids = np.arange(m**7, dtype=np.int64)
    A = np.empty((len(ids), 7), dtype=np.int16)
    for i in range(7):
        A[:, i] = ids % m
        ids //= m
    del ids
    patterns = partial_patterns(m)
    tested = 0
    while batch := list(islice(patterns, 64)):
        B = np.asarray(batch, dtype=np.int16)
        keep = np.empty(len(A), dtype=bool)
        for t in range(0, len(A), 8192):
            vals = A[t:t+8192] @ B[:, :7].T + B[:, 7]
            keep[t:t+8192] = (vals % m != 0).all(axis=1)
        A = A[keep]
        tested += len(B)
    return A, tested

# Independent DP on actual distinct points. Bit x of D[k][y] means
# that some k-element subset sums to (x,y) in C_n^2.
def sumsets(points, n):
    mask = (1 << n)-1
    D = [[0]*n for _ in range(n+1)]
    D[0][0] = 1
    for t, (x, h) in enumerate(points, 1):
        for k in range(min(t,n), 0, -1):
            old, new = D[k-1], D[k]
            for y, bits in enumerate(old):
                if bits:
                    new[(y+h)%n] |= ((bits << x) | (bits >> (n-x))) & mask
    return D

for m in range(2, 8):
    n = 4*m
    survivors, tested = core_survivors(m)
    affine = 0
    coverage = Counter()
    exceptions = []
    for row in survivors:
        a = (0, *map(int, row))
        h = tuple(p//4 + 4*a[p] for p in range(8))
        s = h[1]-h[0]
        standard = (4*s % n == 0 and gcd(h[4]-h[0], n) == 1
                    and all((h[p]-h[p//4*4]-(p%4)*s) % n == 0 for p in range(8)))
        affine += int(standard)
        if not standard:
            exceptions.append(h)
        core = [(p%4+4*t, h[p]) for p in range(8) for t in range(m)]
        D = sumsets(core, n)
        assert len(set(core)) == 2*n and not (D[n][0] & 1)
        uncovered = []
        for u in range(4):
            for v in range(n):
                if v in (h[u], h[4+u]):
                    continue
                covered = [(D[n-1][(-v)%n] >> ((-x)%n)) & 1
                           for x in range(u, n, 4)]
                assert len(set(covered)) == 1
                if not covered[0]:
                    uncovered.append((u,v))
        coverage[4*n-8-len(uncovered)] += 1
        if uncovered:
            q = uncovered[0]
            assert not (sumsets(core+[q], n)[n][0] & 1)
            print("COUNTEREXAMPLE:", dict(m=m,n=n,heights=h,singleton=q,
                                          cardinality=2*n+1,zero_sum_n_subsets=0), flush=True)
            raise SystemExit
    print(dict(m=m,n=n,normalized_cores=m**7,e0_patterns=tested,
               core_survivors=len(survivors),affine_two_rows=affine,
               other_heights=exceptions[:8],outside_classes=4*n-8,
               covered_classes_histogram=dict(coverage)), flush=True)
```
