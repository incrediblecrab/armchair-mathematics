```python
from itertools import combinations
from math import comb
import numpy as np

def capacities(M):
    for i, j, k in combinations(range(M + 3), 3):
        yield (i, j-i-1, k-j-1, M+2-k)

def direct_count(m, cap):
    n = 1 << (m-1)
    I = range(1, 2*n)
    nonbasis = [v for v in I if v.bit_count() != 1]
    # The m code generators have an identity block on the basis positions.
    # Eliminate that block to get actual binary coordinates for each coset.
    H = {v: 1 << i for i, v in enumerate(nonbasis)}
    for i in range(m):
        H[1 << i] = sum(H[v] for v in nonbasis if v & (1 << i))
    extra = 1 << len(nonbasis)
    S = [(H[v], 1 if v.bit_count() == 1 else n//2) for v in I]
    for count, term in zip(cap, [(0,1), (extra,1), (0,2), (extra,n//2)]):
        S += [term]*count
    assert len(S) == 6*n-m-1 < 63
    # dp[l,b,c] counts indexed subsequences with length l and sum (b,c).
    target = 3*n
    dp = np.zeros((target+1, 2*extra, n), dtype=np.int64)
    dp[0,0,0] = 1
    binary = np.arange(2*extra)
    for i, (b,c) in enumerate(S, 1):
        hi = min(i, target)
        dp[1:hi+1] += np.roll(dp[:hi, binary ^ b, :], c, axis=2)
    assert int(dp[target].sum()) == comb(len(S),target)
    return int(dp[target,0,0])

# The two smaller nondegenerate parameters are outside the symbolic domain.
for m in (2,3):
    n = 1 << (m-1)
    rows = [(direct_count(m, cap), cap) for cap in capacities(4*n-m)]
    minimum = min(count for count, cap in rows)
    print("m,n,tested,zero-free,min N_3n:", m,n,len(rows),
          sum(count == 0 for count, cap in rows),minimum)
    print("minimizers:", [cap for count, cap in rows if count == minimum])

for cap in ((0,3,1,24),(1,3,0,24),(3,1,0,24)):
    print("direct group check: m=4", cap, "N24 =", direct_count(4,cap))
```
