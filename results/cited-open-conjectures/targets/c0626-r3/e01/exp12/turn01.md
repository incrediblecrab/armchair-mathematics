```python
from collections import Counter
from itertools import product
import numpy as np

# Each triangle is ordered (left rail, rung, right rail).
s = (np.arange(64)[:, None] >> np.arange(6)) & 1
internal = [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (1, 4)]
c = np.stack([s[:, i] ^ s[:, j] for i, j in internal], axis=1)
T = (c.sum(axis=1)[:, None] + (s[:, 2, None] ^ s[None, :, 0])
     + (s[:, 5, None] ^ s[None, :, 3]))
closed = (T[:, :, None] + T[None, :, :] + T.T[:, None, :]) % 8
print("n=4, all weights 1, distinct cuts by residue:",
      (np.bincount(closed.ravel(), minlength=8) // 2).tolist())

# Restrict every column's two left bits to zero. The forward rails
# then cross exactly when their current right bits are one, independently
# of the next column. Every concatenation of restricted states closes.
keep = (s[:, 0] == 0) & (s[:, 3] == 0)
cross = np.column_stack((c, s[:, 2], s[:, 5]))[keep]
local = Counter()
for start in range(0, 4**9, 4096):
    ids = np.arange(start, start + 4096)[:, None]
    w = 1 + 2 * ((ids >> (2 * np.arange(9))) & 3)
    residues = (w @ cross.T) % 8
    masks = np.bitwise_or.reduce(1 << residues, axis=1)
    values, counts = np.unique(masks, return_counts=True)
    local.update(dict(zip(map(int, values), map(int, counts))))

def add_masks(a, b, m):
    out = 0
    for j in range(m):
        if (b >> j) & 1:
            out |= ((a << j) | (a >> (m - j))) & ((1 << m) - 1)
    return out

dp = Counter({1: 1})
for k in range(1, 4):
    nxt = Counter()
    for a, ca in dp.items():
        for b, cb in local.items():
            nxt[add_masks(a, b, 8)] += ca * cb
    dp = nxt
    print("restricted columns:", k, "distinct tables:", len(dp),
          "full tables:", dp[255], "weightings missing 4:",
          sum(v for a, v in dp.items() if not (a & 16)))
assert sum(dp.values()) == 4**27

# At every exponent, the four free vertices induce the path (2,1,4,5).
# Modulo 4 their weighted cut polynomial has four odd linear
# coefficients and coefficient 2 for each of the three path products.
profiles = Counter()
for d in product((1, 3), repeat=4):
    h = [0] * 4
    for x in product((0, 1), repeat=4):
        r = (sum(a*b for a, b in zip(d, x))
             + 2*sum(x[i]*x[i+1] for i in range(3))) % 4
        h[r] += 1
    profiles[tuple(h)] += 1
print("mod-4 local count profiles and multiplicities:", sorted(profiles.items()))
print("all coefficient patterns cover C4:", all(min(h) > 0 for h in profiles))
```
