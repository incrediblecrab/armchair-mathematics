```python
from itertools import combinations, permutations, product
from collections import Counter
from fractions import Fraction
from math import lcm, gcd
import numpy as np
from scipy.optimize import linprog

def integral(v):
    q = [Fraction(float(t)).limit_denominator(10000) for t in v]
    d = lcm(*(t.denominator for t in q))
    a = [int(d*t) for t in q]
    g = gcd(*a)
    assert g > 0
    return np.array([t//g for t in a], dtype=np.int64)

for n in (5, 6):
    pairs = list(combinations(range(n), 2))
    i, j = np.array(pairs).T
    weights = 3**np.arange(len(pairs), dtype=np.int64)
    perms = np.array(list(permutations(range(n))))
    positions = n*perms[:, i] + perms[:, j]
    size = 3**len(pairs)
    seen = np.zeros(size, dtype=bool)
    # First minimize largest coefficient, then sum of coefficients.
    pools = [np.array(sorted((z for z in product(range(k+1), repeat=n)
                             if max(z) == k), key=sum), dtype=np.int16)
             for k in range(1, 5)]
    hist = Counter()
    binary_support = Counter()
    examples = {}
    labeled = strong = all_classes = beyond_pool = 0

    for code in range(size):
        if seen[code]:
            continue
        a = np.zeros((n, n), dtype=np.int16)
        digits = (code//weights) % 3
        a[i,j], a[j,i] = digits == 1, digits == 2
        orbit = (a + 2*a.T).ravel()[positions] @ weights
        assert code in orbit and not seen[orbit].any()
        seen[orbit] = True
        all_classes += 1
        reach = np.eye(n, dtype=bool) | (a != 0)
        for k in range(n):
            reach |= reach[:,k:k+1] & reach[k:k+1,:]
        if not reach.all():
            continue
        strong += 1
        labeled += len(np.unique(orbit))
        second = (a@a > 0) & (a == 0) & ~np.eye(n, dtype=bool)
        M = a - second.astype(np.int16)
        for k, Y in enumerate(pools, start=1):
            hits = np.flatnonzero((Y@M <= 0).all(axis=1))
            if len(hits):
                y = Y[hits[0]]
                hist[k] += 1
                if k == 1:
                    binary_support[int(y.sum())] += 1
                break
        else:
            beyond_pool += 1
            r = linprog(np.zeros(n), A_ub=M.T, b_ub=np.zeros(n),
                        A_eq=np.ones((1,n)), b_eq=[1], bounds=(0, None))
            if not r.success:
                p = linprog(np.ones(n), A_ub=-M, b_ub=-np.ones(n), bounds=(1, None))
                assert p.success
                x = integral(p.x)
                assert (x >= 1).all() and (M@x >= 1).all()
                print("PRIMAL", n, code, a.tolist(), x.tolist(), flush=True)
                break
            y = integral(r.x)
        assert np.all(y >= 0) and np.any(y > 0) and np.all(y@M <= 0)
        if int(max(y)) not in examples:
            examples[int(max(y))] = (code, y.tolist(), (y@M).tolist())
    else:
        assert seen.all() and sum(hist.values()) + beyond_pool == strong
        print(dict(n=n, all_classes=all_classes, strongly_connected_classes=strong,
                   strongly_connected_labeled=labeled, minimum_max_entry=dict(sorted(hist.items())),
                   minimum_binary_support=dict(sorted(binary_support.items())),
                   beyond_pool=beyond_pool, examples=examples), flush=True)
        continue
    break
```
