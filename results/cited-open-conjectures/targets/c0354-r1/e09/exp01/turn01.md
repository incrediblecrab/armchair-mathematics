```python
from itertools import product
from math import comb, prod
import numpy as np

def katona(m):
    r = m - m % 2
    return (1 << (m-r)) * sum(comb(r, j) for j in range((r+12)//2, r+1))

splits = {m: katona(m)*katona(61-m) for m in range(12, 50)}
P = max(splits.values())
print("product maximum, splits, next distinct size:",
      P, [m for m in splits if splits[m] == P], max(v for v in splits.values() if v < P))

# x counts first-half ones; y counts second-half zeros in reversed block order.
d = (24, 5, 1)
t = np.array(list(product(*(range(k+1) for k in d))), dtype=np.int16)
h = np.array(d, dtype=np.int16)
rank = t.sum(1)
w = np.array([prod(comb(k, int(z)) for k, z in zip(d, row)) for row in t], dtype=np.int64)
s = t[:, None, :] + t[None, :, :] - h
f = np.maximum(s, 0).sum(2).astype(np.int8)
g = np.maximum(-s, 0).sum(2).astype(np.int8)
del s
F, G = f.diagonal(), g.diagonal()
ok = ((F[:, None] + G[None, :] >= 12) &
      (G[:, None] + F[None, :] >= 11) & (f+g >= 12))
Q = np.flatnonzero(rank >= 21)
base = (rank[:, None] >= 21) & (rank[None, :] >= 21)
W = w[:, None]*w[None, :]
H0 = int(W[base].sum())
assert ok[base].all() and 2*H0 == P
print("half-orbit types, all orbits, self-compatible, baseline orbits, baseline weight:",
      len(t), ok.size, int(ok.sum()), int(base.sum()), H0)

# Check every baseline pair and every single outsider against the full baseline.
fq, gq = f[:, Q], g[:, Q]
bw = W[np.ix_(Q,Q)]
outs = np.argwhere(ok & ~base)
loss = np.zeros_like(W)
best = None
bestcount = 0
for x, y in outs:
    conflict = ((fq[x, :, None] + gq[y, None, :] < 12) |
                (gq[x, :, None] + fq[y, None, :] < 11) |
                (gq[y, :, None] + fq[x, None, :] < 12) |
                (fq[y, :, None] + gq[x, None, :] < 12))
    L = int(np.sum(bw, where=conflict))
    loss[x,y] = L
    gain = int(W[x,y])-L
    if best is None or gain > best:
        best, bestcount = gain, 0
        record = (tuple(map(int,t[x])), tuple(map(int,(h-t[y])[::-1])),
                  int(W[x,y]), L, int(conflict.sum()))
    if gain == best:
        bestcount += 1
mins = [60]*4
for x, y in np.argwhere(base):
    for k, arr in enumerate((fq[x,:,None]+gq[y,None,:], gq[x,:,None]+fq[y,None,:],
                             gq[y,:,None]+fq[x,None,:], fq[y,:,None]+gq[x,None,:])):
        mins[k] = min(mins[k], int(arr.min()))
assert all(a >= b for a,b in zip(mins, (12,11,12,12)))
print("baseline ordered-pair minima (I,O,D,Drev):", mins)
print("outsiders, best singleton gain, ties, witness (left counts,right counts,added,deleted,deleted orbits):",
      len(outs), best, bestcount, record)

# Compatible groups of outsiders: exchange any combination of the three mirrored
# block pairs between the two product factors. Compute the exact displaced union,
# not the sum of singleton losses. Also test every initial segment ordered by loss/weight.
from fractions import Fraction
for mask in range(1,8):
    swap = np.array([(mask >> i) & 1 for i in range(3)], dtype=bool)
    lx = t[:, ~swap].sum(1)[:,None] + (h[swap]-t[:,swap]).sum(1)[None,:]
    ry = t[:, ~swap].sum(1)[None,:] + (h[swap]-t[:,swap]).sum(1)[:,None]
    alt = (lx >= 21) & (ry >= 21)
    assert ok[alt].all() and int(W[alt].sum()) == H0
    S = [tuple(row) for row in np.argwhere(alt & ~base)]
    S.sort(key=lambda z: (Fraction(int(loss[z]), int(W[z])), z))
    N = np.zeros_like(bw, dtype=bool)
    added = deleted = 0
    top = None
    for i,(x,y) in enumerate(S,1):
        C = ((fq[x,:,None]+gq[y,None,:] < 12) | (gq[x,:,None]+fq[y,None,:] < 11) |
             (gq[y,:,None]+fq[x,None,:] < 12) | (fq[y,:,None]+gq[x,None,:] < 12))
        added += int(W[x,y])
        deleted += int(np.sum(bw, where=C & ~N))
        N |= C
        if top is None or added-deleted > top[0]:
            top = (added-deleted, i, added, deleted)
    print("mirrored swap", mask, "outsider orbits", len(S),
          "full added/deleted", (added,deleted), "best nonempty prefix (gain,k,added,deleted)", top)
```
