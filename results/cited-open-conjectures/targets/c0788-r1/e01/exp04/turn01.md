```python
from collections import Counter
from itertools import product
from math import gcd
import numpy as np

def add_row(dp, height, cap):
    out = dp.copy()
    for j in range(1, cap + 1):
        out[j:] += np.roll(dp[:-j], j * height, axis=1)
    return out

def scan(n):
    # Delete one point from each fiber. Any n-point selection must now
    # use both strides, and every fiber it uses is partial in the original set.
    h, t = n // 2 - 1, n // 3 - 1
    j = np.arange(t + 1)
    base = np.zeros((n + 1, n), dtype=np.int64)
    base[:h + 1, 0] = 1
    total = missed = 0
    low, high, example = None, 0, None

    # Translate the first half-row to 0. Unit scaling sends each odd
    # second height b to gcd(b,n) and permutes the allowed third-row triples.
    for b, weight in Counter(gcd(x, n) for x in range(1, n, 2)).items():
        two = add_row(base, b, h)
        available = [x for x in range(1, n) if x != b]
        for ic, c in enumerate(available[:-2]):
            three = add_row(two, c, t)
            for iq in range(ic + 1, len(available) - 1):
                q = available[iq]
                four = add_row(three, q, t)
                for z in available[iq + 1:]:
                    if (c + q + z) % 3 == 0:
                        continue
                    ways = int(four[n - j, (-z * j) % n].sum())
                    total += weight
                    missed += weight * (ways == 0)
                    if low is None or ways < low:
                        low, example = ways, (0, b, c, q, z)
                    high = max(high, ways)
    print(f"n={n} anchored_height_patterns={total} without_witness={missed} "
          f"min_max_count_vectors=({low},{high}) minimizer={example}", flush=True)
    return low, example

for n in range(12, 61, 6):
    low, heights = scan(n)
    if n != 12:
        continue
    strides = (2, 2, 3, 3, 3)
    vectors = [k for k in product(*(range(n // d) for d in strides))
               if sum(k) == n and sum(a*b for a, b in zip(k, heights)) % n == 0]
    assert len(vectors) == low
    print("n=12 first minimizing witness vector:", vectors[0] if vectors else None)

    # Independent squarefree subset count on the actual points, with no pruning.
    starts = (1, 0, 2, 1, 0)
    u, v = 5, next(y for y in range(n) if y not in heights)
    pts = [(x, y) for a, d, y in zip(starts, strides, heights)
           for x in range(a, n, d)]
    assert len(set(pts + [(u, v)])) == 2*n + 1
    dp = np.zeros((n + 1, n, n), dtype=np.int64)
    dp[0, 0, 0] = 1
    for i, (x, y) in enumerate(pts):
        for k in range(min(n, i + 1), 0, -1):
            dp[k] += np.roll(dp[k - 1], (x, y), axis=(0, 1))
    print("n=12 direct zero-subset counts:",
          f"starts={starts} heights={heights} singleton={(u,v)}",
          f"excluding={dp[n,0,0]} including={dp[n-1,(-u)%n,(-v)%n]}",
          flush=True)
```
