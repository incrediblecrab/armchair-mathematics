```python
from itertools import product
from math import comb
import numpy as np

# Independent indexed DP for one atom; every entry is at most 2**47.
units = np.eye(4, dtype=int)
terms = [units[0]] + [e for e in units[1:] for _ in range(15)] + [np.ones(4, dtype=int)]
dp = np.zeros((48, 2, 16, 16, 16), dtype=np.int64)
dp[0, 0, 0, 0, 0] = 1
for g in terms:
    dp[1:] += np.roll(dp[:-1], tuple(g), axis=(1, 2, 3, 4))
assert dp.sum(axis=(1, 2, 3, 4)).tolist() == [comb(47, b) for b in range(48)]

Z = np.array(list(product(range(4), repeat=3)))
X = np.array([(i, *(4*z)) for i in range(2) for z in Z])
negX = (-X) % [2, 16, 16, 16]
pos = dp[(slice(None), *X.T)].astype(object)
neg = dp[(slice(None), *negX.T)].astype(object)
# K[x,y] counts 48-term choices with b terms of the second atom
# summing to x before applying M, and 48-b terms of the first summing to -y.
K = pos[1:].T @ neg[47:0:-1]
H = np.array(list(product(range(2), repeat=9))).reshape(-1, 3, 3)
cs = list(product(range(2), repeat=3))
reps = [((1,2,4),1), ((1,2,5),6), ((1,2,7),3), ((1,3,5),3),
        ((1,3,6),6), ((1,3,7),6), ((3,5,7),3)]
ids = np.arange(64)
enc = np.array([16, 4, 1])
total = survivors = 0
print("columns | minimum #exchange sums on subgroup | minimum indexed count on subgroup")
for cols, mult in reps:
    P = np.array([[(j >> k) & 1 for j in cols] for k in range(3)])
    Y = (Z @ (P + 2*H).transpose(0, 2, 1)) % 4
    V = K[ids, Y @ enc]
    base, hits = V.sum(axis=1), (V != 0).sum(axis=1)
    minN = minH = None
    for c in cs:
        V = K[64 + ids, 64 + ((Y + 2*np.array(c)) % 4) @ enc]
        n, h = base + V.sum(axis=1), hits + (V != 0).sum(axis=1)
        m, t = int(n.min()), int(h.min())
        minN = m if minN is None else min(minN, m)
        minH = t if minH is None else min(minH, t)
        survivors += mult * int((n == 0).sum())
        total += mult * len(n)
    print(cols, minH, minN)
print("zero restricted indexed counts:", survivors, "out of", total)
```
