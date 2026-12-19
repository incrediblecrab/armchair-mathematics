```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Squarefree cyclic family: four distinct local vectors with coefficients
# (1,u1,u2,u3), uj in {0,1}, at every site, plus the all-ones singleton.
# At r >= 7 the gap outside the stencil is at least 4, so the anchor is unique.
tails = list(product(range(2), repeat=3))
states = list(product(range(3), repeat=3))
idx = {s:i for i,s in enumerate(states)}
K = 18

def base_and_pump(motif, bit):
    edges = []
    for mask in range(16):
        h = mask.bit_count()
        v = tuple(sum(motif[i][j] for i in range(4) if mask >> i & 1)
                  for j in range(3))
        pp, qq = [], []
        for p,(x,y,z) in enumerate(states):
            if (x + h + bit) % 3 == 0:
                pp.append(p)
                qq.append(idx[((y+v[0])%3, (z+v[1])%3, v[2]%3)])
        assert len(set(qq)) == len(qq) == 9
        edges.append((h, np.array(pp), np.array(qq)))

    # At most 16**9 indexed choices per initial state, so int64 is exact.
    dp = np.zeros((27,27,K+1), dtype=np.int64)
    ii = np.arange(27)
    dp[ii,ii,0] = 1
    for n in range(1,10):
        nxt = np.zeros_like(dp)
        for h,pp,qq in edges:
            nxt[:,qq,h:] += dp[:,pp,:K+1-h]
        dp = nxt
        if n == 7:
            base = dp[ii,ii,15-bit].copy()
    return base, dp[ii,ii,18].copy()

# A length-7 base and a length-9 pump with the same boundary state and
# singleton bit give a zero sum of length 15+18j at rank 7+9j.
hist = Counter()
out = []
for motif in combinations(tails,4):
    totals, compatible = [], []
    for bit in (0,1):
        a,b = base_and_pump(motif,bit)
        totals.append(int(a.sum()))
        compatible.append([i for i in range(27) if a[i] and b[i]])
    hist[tuple(bool(x) for x in compatible)] += 1
    out.append((sum(totals), motif, totals, compatible))
print("all-ranks certificate histogram (without singleton, with singleton):", sorted(hist.items()))
print("rank-7 min and max total indexed count:", min(x[0] for x in out), max(x[0] for x in out))
for total,motif,counts,compat in sorted(out)[:3]:
    print("tails", motif, "rank-7 counts", counts,
          "first compatible boundary per bit", [states[v[0]] if v else None for v in compat])
print("uncertified motifs:", [m for total,m,c,v in out if not any(v)])
```
