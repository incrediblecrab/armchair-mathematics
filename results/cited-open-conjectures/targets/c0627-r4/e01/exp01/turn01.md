```python
from itertools import combinations
from math import comb
import numpy as np

# x = a + 3*b encodes a + b*t; g = x + 9*y encodes (x,y).
def square(x):
    a, b = x % 3, x // 3
    return (a*a - b*b) % 3 + 3*((2*a*b) % 3)

def sub(g, h):
    return sum(((g // p - h // p) % 3)*p for p in (1, 3, 9, 27))

points = [x + 9*square(x) for x in range(9)]
back = np.array([[sub(g, h) for g in range(81)] for h in points])
js = [0, 3, 6, 9, 12, 15]
blocks = {}

for s in range(4, 10):  # the other slice has 13-s <= 9 support points
    for has_single in (False, True):
        keys, rows = [], []
        n = 2*s - int(has_single)
        mass = [comb(n, d) for d in range(19)]
        for support in combinations(range(9), s):
            for single in (support if has_single else (None,)):
                dp = np.zeros((19, 81), dtype=np.int64)
                dp[0, 0] = 1
                used = 0
                for x in support:
                    for _ in range(1 if x == single else 2):
                        # Advanced indexing copies the old rows before updating.
                        dp[1:used+2] += dp[:used+1][:, back[x]]
                        used += 1
                assert dp.sum(axis=1).tolist() == mass
                keys.append((support, single))
                rows.append(dp[js])
        blocks[s, has_single] = keys, np.stack(rows)

for swapped in (False, True):
    # For lower sum g, the upper sum before orientation must be -g or -swap(g).
    match = [sub(0, g//9 + 9*(g % 9) if swapped else g) for g in range(81)]
    hist = np.zeros(7, dtype=np.int64)
    best = {}
    for s in range(4, 10):
        for lower_single in (False, True):
            lk, L = blocks[s, lower_single]
            rk, R = blocks[13-s, not lower_single]
            splits = np.stack([
                L[:, 5-i, :] @ R[:, i, :][:, match].T for i in range(6)
            ], axis=2)
            hits = np.count_nonzero(splits, axis=2)
            total = splits.sum(axis=2)
            assert total.max() <= comb(25, 15)
            hist += np.bincount(hits.ravel(), minlength=7)
            for label, metric in (("nonempty intersections", hits), ("indexed N15", total)):
                a, b = np.unravel_index(metric.argmin(), metric.shape)
                value = int(metric[a, b])
                if label not in best or value < best[label][0]:
                    sizes = [int(np.count_nonzero(
                        (L[a, 5-i] > 0) & (R[b, i, match] > 0)
                    )) for i in range(6)]
                    assert (np.array(sizes) > 0).tolist() == (splits[a, b] > 0).tolist()
                    best[label] = (value, lk[a], rk[b], sizes, splits[a, b].tolist())
    assert hist.sum() == 13*comb(18, 13) == 111384
    print("upper:", "(x^2,x,1)" if swapped else "(x,x^2,1)")
    print("histogram indexed by number of nonempty intersections 0..6:", hist.tolist())
    for label, record in best.items():
        print("minimum", label, "(value, lower, upper, intersection sizes, indexed split counts):", record)
```
