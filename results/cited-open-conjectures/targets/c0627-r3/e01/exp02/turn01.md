```python
from itertools import combinations, combinations_with_replacement
from math import comb
import numpy as np

r, w = 9, 4
L, M = 1 << r, 4*r
chars = np.arange(L)
wt = np.array([x.bit_count() for x in range(L)], dtype=np.int64)
masks = tuple(range(1, 1 << (w+1), 2))  # anchor at 0, forward offsets 1,...,4
flips = tuple((1 << a) | (1 << b) for a,b in combinations(range(1,w+1), 2))

def rot(m, i):
    return ((m << i) | (m >> (r-i))) & (L-1)

bit = {m: wt[chars & m] % 2 for m in masks}
orbit = {m: sum(wt[chars & rot(m,i)] % 2 for i in range(r)) for m in masks}

def K(j, t, n):
    # [z^j](1-z)^t (1+z)^(n-t)
    return sum((-1)**i * comb(t,i) * comb(n-t,j-i)
               for i in range(max(0,j-n+t), min(t,j)+1))

# For a character negative on t columns, K(d,t,M) counts signed
# omissions of size d. The full-column XOR has character (-1)^t.
table = np.array([
    [(-1)**t * sum(3**h * K(h,u,r) * K(2*h,t,M) for h in range(r+1))
     for u in range(r+1)]
    for t in range(M+1)], dtype=np.int64)
zero4 = np.array([K(4,t,M) for t in range(M+1)], dtype=np.int64)
assert L * 4**r * comb(M,M//2) < 2**63  # absolute bound before Fourier division

rows = []
for base in combinations_with_replacement(masks, 4):
    n0 = sum(orbit[m] for m in base)
    edits = [(m,f) for m in sorted(set(base)) for f in flips]
    n = n0 + np.stack([bit[m^f] - bit[m] for m,f in edits])
    nums = table[n, wt].sum(axis=1)
    fours = zero4[n].sum(axis=1)
    assert np.all(nums % L == 0) and np.all(fours % L == 0)
    for (m,f), num, four in zip(edits, nums//L, fours//L):
        N, Q = int(num), int(four)
        even_total = sum(v.bit_count() for v in base) % 2 == 0
        assert N >= 0 and Q >= 0 and (not even_total or N >= 9*Q)
        rows.append((base,m,f,N,Q))

def show(label, subset):
    lo = min(subset, key=lambda x:x[3])
    print(label, "cases",len(subset), "N36_min_max",(lo[3],max(x[3] for x in subset)),
          "zero_counts",sum(x[3]==0 for x in subset),
          "min_XOR0_quartets",min(x[4] for x in subset),
          "argmin=(base,original,flip,N36,quartets)",lo)

for width in (4,3):
    window = [x for x in rows if (max(x[0]) | x[2]) < (1 << (width+1))]
    for distinct in (True,False):
        pool = [x for x in window if not distinct or len(set(x[0])) == 4]
        label = f"forward_width={width} {'distinct' if distinct else 'multisets'}"
        show(label+" anchored",pool)
        show(label+" pristine_XOR_zero",
             [x for x in pool if sum(m.bit_count() for m in x[0])%2 == 0])
        show(label+" all_odd_weight",
             [x for x in pool if all(m.bit_count()%2 for m in x[0])])
```
