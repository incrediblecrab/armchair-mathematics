```python
from itertools import product, combinations
from collections import Counter
from math import comb
import numpy as np

def triples(q):
    return np.array(list(product(range(q), repeat=3)), dtype=np.int16)

v = triples(4)
cols = np.array(list(combinations(range(64), 3)))
p = ((v & 1) @ np.array([4, 2, 1]))[cols]
ok = ((p != 0).all(1) & (p[:, 0] != p[:, 1]) &
      (p[:, 0] != p[:, 2]) & (p[:, 1] != p[:, 2]) &
      ((p[:, 0] ^ p[:, 1] ^ p[:, 2]) != 0))
bases = v[cols[ok]].transpose(0, 2, 1)
hard = []
for B in np.array_split(bases, 56):
    x = (-(B @ v.T)) & 3
    bare = (x.sum(1) + v.sum(1) == 12).any(1)
    hard.extend(B[~bare])
assert len(bases) == 14336 and len(hard) == 120

# At q=8, doubling a bare mod-4 solution gives length 24 and even
# f-count, regardless of the parity of the original f-count.
lifts = 4*np.array(list(product(range(2), repeat=9)),
                   dtype=np.int16).reshape(-1, 3, 3)
y = triples(8)
ys = y.sum(1, dtype=np.int16)
masks = sorted(product(range(2), repeat=4), key=sum)
t = np.array([4, 0, 0], dtype=np.int16)
mult = len(lifts)*6
hist = Counter({0: (len(bases)-len(hard))*mult})
bare_impossible = 0
worst, example, missing = -1, None, None

for base in hard:
    A = base + lifts
    negay = -(A @ y.T)
    close = (A.sum(2, dtype=np.int16) + t) & 7
    pending = np.arange(len(A))
    for h,cu,f,cv in masks:
        if not len(pending):
            break
        w = cu + f*t + cv*close[pending]
        x = (negay[pending] - w[:,:,None]) & 7
        marked = h+cu+f+cv
        length_ok = (x.sum(1, dtype=np.int16) + ys + marked == 24)
        if marked == 0:
            bare_impossible += 6*int((~length_ok.any(1)).sum())
        hit = (length_ok & (((ys+h+cu+f) & 1) == 0)).any(1)
        hist[marked] += 6*int(hit.sum())
        if hit.any() and marked > worst:
            worst = marked
            example = A[pending[np.flatnonzero(hit)[0]]].copy()
        pending = pending[~hit]
    hist["none"] += 6*len(pending)
    if len(pending) and missing is None:
        missing = A[pending[0]].copy()

assert sum(hist.values()) == 86016 * 512
print("q=8 ordered matrices:", sum(hist.values()))
print("certified by doubling an unmarked q=4 solution:",
      (len(bases)-len(hard))*mult)
print("minimum required number of marked terms:",
      {j:hist[j] for j in [0,1,2,3,4,"none"]})
print("no unmarked witness even ignoring parity:", bare_impossible)

# Independent indexed-subsequence count for a failure if one exists,
# otherwise for a matrix requiring the most marked terms.
A = missing if missing is not None else example
I = np.eye(3, dtype=np.int16)
U = [(1,0* t)] + [(0,r) for r in I]*7 + [(1,I.sum(0))]
V = [(1,t)] + [(1,c) for c in A.T]*7 + [(0,(t+A.sum(1)) & 7)]
dp = np.zeros((25,2,8,8,8), dtype=np.int64)
dp[0,0,0,0,0] = 1
for b,r in U+V:
    dp[1:] += np.roll(dp[:-1], (b,*map(int,r)), axis=(1,2,3,4))
assert dp[24].sum() == comb(46,24)
assert (dp[24,0,0,0,0] == 0) == (missing is not None)
print("example A (rows):", A.tolist(), "minimum marks:",
      "none" if missing is not None else worst,
      "indexed N24:", int(dp[24,0,0,0,0]))
```
