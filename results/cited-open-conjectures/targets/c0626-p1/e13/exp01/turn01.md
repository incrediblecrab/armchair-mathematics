```python
from itertools import product
from collections import Counter, defaultdict
from math import comb
import numpy as np

# Removing one copy on each side of a split preserves the target.
# Thus every failing histogram has a failing squarefree odd part.
failures = []
weighted = Counter()
classes = Counter()
bad_weighted = Counter()
bad_classes = Counter()

for r, flats in [(1, 117), (2, 39), (3, 1)]:
    n = 3**r
    powers = 3**np.arange(r)
    digits = np.arange(n)[:, None] // powers % 3
    frame = [0] + list(map(int, powers))
    order = np.array(frame + [i for i in range(n) if i not in frame])
    label = np.argsort(order)
    f = len(frame)
    add = ((digits[:, None] + digits[None, :]) % 3) @ powers
    sub = ((digits[:, None] - digits[None, :]) % 3) @ powers

    cols = np.array(list(product(range(1, n), repeat=r)))
    linear = ((digits[None, :, :] @ digits[cols]) % 3) @ powers
    linear = linear[np.all(np.sort(linear, axis=1) == np.arange(n), axis=1)]
    perms = np.concatenate([
        label[add[t, linear[:, order]]].astype(np.uint8) for t in range(n)
    ])
    bits = np.array([1 << i for i in range(n)], dtype=np.uint32)
    preframes = np.bitwise_or.reduce(
        bits[np.argsort(perms, axis=1)[:, :f]], axis=1
    )
    seen = np.zeros(1 << (n-f), dtype=np.bool_)
    for tail in range(len(seen)):
        if seen[tail]:
            continue
        k = f + tail.bit_count()
        if k % 2 or k > 14:
            continue
        mask = (tail << f) | ((1 << f)-1)
        support = [i for i in range(n) if mask >> i & 1]
        eligible = np.flatnonzero((preframes & mask) == preframes)
        image = np.bitwise_or.reduce(bits[perms[eligible][:, support]], axis=1)
        seen[image >> f] = True
        stab = int(np.count_nonzero(image == mask))
        assert stab and len(perms) % stab == 0
        weight = flats * (len(perms) // stab)
        classes[k] += 1
        weighted[k] += weight

        pts = order[support]
        h = k // 2
        dp = np.zeros((h+1, n), dtype=np.int64)
        dp[0, 0] = 1
        for x in pts:
            dp[1:] += dp[:-1][:, sub[:, x]]
        target = int(((2*digits[pts].sum(axis=0)) % 3) @ powers)
        assert dp[h].sum() == comb(k, h)
        if dp[h, target] == 0:
            bad_weighted[k] += weight
            bad_classes[k] += 1
            failures.append((r, tuple(sorted(map(int, pts)))))

for k in range(2, 15, 2):
    assert weighted[k] == comb(27, k), (k, weighted[k], comb(27, k))
    print("odd support size, affine classes, failing classes, failing labeled sets:",
          k, classes[k], bad_classes[k], bad_weighted[k])
print("Failing odd-part representatives (dimension, base-3 point codes):")
print(failures)
```
