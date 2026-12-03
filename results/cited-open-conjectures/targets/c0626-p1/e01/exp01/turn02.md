```python
from math import comb
import numpy as np

def search(m):
    n = 1 << (m - 1)
    M = 4*n - m
    d = n//2 - 1
    assert (d*d) % n == 1

    # For exact z,t, the required core weight is j = t + d*z mod n.
    # Given the B capacity, maximize feasible y to minimize required A.
    points = [[], []]
    for z in range(3*n + 1):
        for j in range(m + 1):
            L = 3*n if j == 0 else 2*n
            for t in range((j - d*z) % n, L - z + 1, n):
                points[int(j != 0)].append((z, t, L-z-t))
    points = [np.array(p, dtype=np.int32).T for p in points]

    axis = np.arange(M + 1, dtype=np.int32)
    fail_empty = fail_nonempty = fail_both = tested = 0
    examples = []
    for B in range(M + 1):
        W = M - B
        A = W - axis[:W+1, None] - axis[None, :W+1]
        valid = A >= 0
        misses = []
        for z, t, xy in points:
            y = np.minimum(B, xy)
            y -= (y - t) % 2
            keep = (z + t <= W) & (y >= 0)
            need = np.full(A.shape, M + 1, dtype=np.int32)
            need[z[keep], t[keep]] = xy[keep] - y[keep]
            # After both prefix minima, need[C,E] permits every z<=C,t<=E.
            np.minimum.accumulate(need, axis=1, out=need)
            np.minimum.accumulate(need, axis=0, out=need)
            misses.append(valid & (A < need))
        fail_empty += np.count_nonzero(misses[0])
        fail_nonempty += np.count_nonzero(misses[1])
        bad = misses[0] & misses[1]
        fail_both += np.count_nonzero(bad)
        tested += np.count_nonzero(valid)
        if len(examples) < 3 and np.any(bad):
            for C, E in np.argwhere(bad)[:3-len(examples)]:
                examples.append((int(A[C,E]), B, int(C), int(E)))

    assert tested == comb(M+3, 3)
    if m == 4:
        assert (tested, fail_empty, fail_both) == (4495, 606, 0)
    print(f"m={m} n={n} D={3*n-m} length={6*n-m-1} tested={tested} "
          f"no_empty_core={fail_empty} no_nonempty_core={fail_nonempty} "
          f"no_3n_zero_sum={fail_both} examples={examples}", flush=True)
    return bool(examples)

for m in range(4, 9):
    if search(m):
        break
```
