```python
from itertools import combinations, product
from math import comb
import numpy as np

n = 20
m = n // 4
divs = [h for h in range(1, n + 1) if n % h == 0]
corners = list(product(range(2), repeat=2))
pairs = [list(combinations([h for h in divs if h % 4 == b], 2))
         for a, b in corners]

for heights in product(*pairs):
    packets = [(a, h) for (a, b), pair in zip(corners, heights) for h in pair]
    points = [(a + 4*j, h % n) for a, h in packets for j in range(m)]
    assert len(set(points)) == 2*n
    assert comb(2*n + 1, n) < 2**63
    dp = np.zeros((n + 1, n, n), dtype=np.int64)
    dp[0, 0, 0] = 1
    for x, y in points:
        dp[1:] += np.roll(dp[:-1], (x, y), axis=(1, 2))
    assert int(dp[n].sum()) == comb(2*n, n)
    base = int(dp[n, 0, 0])
    print("packets:", packets, "zero sums without extra:", base)
    for u in (2, 3):
        print("u =", u, "(h*, zero sums using extra, total):",
              [(h, int(dp[n-1, -u % n, -h % n]),
                base + int(dp[n-1, -u % n, -h % n])) for h in divs])

    # Reconstruct a base-only certificate with as few partial packets as possible.
    half = list(product(range(m + 1), repeat=4))
    right = {}
    for ks in half:
        s = sum(ks)
        y = sum(k*h for k, (a, h) in zip(ks, packets[4:])) % n
        right.setdefault((s, y), []).append(ks)
    best = None
    for left in half:
        s = n - sum(left)
        if s % 4:
            continue
        y = -sum(k*h for k, (a, h) in zip(left, packets[:4])) % n
        for tail in right.get((s, y), ()):
            ks = left + tail
            p = sum(0 < k < m for k in ks)
            if p and (best is None or (p, ks) < best):
                best = (p, ks)
    if best:
        _, ks = best
        j = next(i for i, k in enumerate(ks) if 0 < k < m)
        indices = [tuple(range(k)) for k in ks]
        for choice in combinations(range(m), ks[j]):
            indices[j] = choice
            S = [(a+4*t, h % n) for (a, h), ts in zip(packets, indices) for t in ts]
            if sum(x for x, y in S) % n == 0:
                sums = tuple(map(sum, zip(*S)))
                assert len(set(S)) == n and all(v % n == 0 for v in sums)
                print("base witness: packet index sets =", indices, "integer sums =", sums)
                break
        else:
            raise AssertionError("partial-packet lift failed")
```
