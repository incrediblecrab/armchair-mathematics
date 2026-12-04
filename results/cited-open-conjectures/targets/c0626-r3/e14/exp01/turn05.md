```python
from collections import Counter
import numpy as np

# Translate the last frame label to 0. The residue span is F_3^4.
# The fifth coordinate of each lifted core label is 3*t_i. Subtract
# three times an affine functional of the first four residues from
# that coordinate to set t_i=0 on the five frame labels.
p = 3**np.arange(4)
V = np.arange(81)[:,None] // p % 3
plus = ((V[:,None]+V) % 3) @ p
neg = (-V % 3) @ p
R = V[np.array([1,3,9,27,81,14,32,42,53,71]) % 81]
Y = (np.arange(3**10)[:,None] // (3**np.arange(10)) % 3).astype(np.int16)
w = Y.sum(1)
sums = (Y @ R % 3) @ p
B = Y[(w%3 == 0) & (sums == 0)]
Bp = (-B) % 3
hn = (45-B.sum(1))//3
hp = (45-Bp.sum(1))//3
target = neg[(((B != 0) @ R) % 3) @ p]
T = (np.arange(243)[:,None] // (3**np.arange(5)) % 3).astype(np.int16)
orth = (B[:,5:] @ T.T) % 3 == 0
print("low tag kernel size", len(B), "normal assignments", len(T))
hist = Counter()
pending = []
for short in range(10):
    H = {}
    for h in range(16):
        for f in (0,1):
            sel = (w == h) & ((Y[:,short] != 2) if f else True)
            H[2*h+f] = np.bincount(sums[sel],minlength=81) > 0
    k = (2*hn + (B[:,short] == 2))*32 + 2*hp + (Bp[:,short] == 2)
    win = np.zeros(len(B),dtype=bool)
    for code in np.unique(k):
        x = np.flatnonzero(~H[code//32])
        y = np.flatnonzero(~H[code%32])
        bad = np.bincount(plus[np.ix_(x,y)].ravel(),minlength=81)>0
        take = k == code
        win[take] = ~bad[target[take]]
    counts = orth[win].sum(0)
    hist.update(map(int,counts))
    pending.extend((short,int(t)) for t in np.flatnonzero(counts==0))
print("opposite-pair witness histogram (oriented words per case)",sorted(hist.items()))
print("marked normal cases tested",10*len(T),"open",len(pending),
      "open by mark",dict(Counter(i for i,t in pending)),"first 40",pending[:40])
```
