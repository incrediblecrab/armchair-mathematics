```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, islice
from functools import reduce
from operator import xor
from math import comb
import numpy as np

# Test whether just the patterns (6,6,6,0), (6,6,0,6), (6,0,6,6)
# already exclude every binary labelling, without comparing orientations.
pairs = tuple(combinations(range(8), 2))
planes = [sum(1 << x for x in range(1,16) if (x & a).bit_count()%2 == 0)
          for a in range(1,16)]
hist = Counter()
example = {}
for b in combinations_with_replacement(range(16), 8):
    s = reduce(xor, b)
    mask = 0
    for i,j in pairs:
        mask |= 1 << (s ^ b[i] ^ b[j])  # complementary six indexed terms
    if mask & 1:
        hist["contains zero"] += 1
    else:
        n = sum((h & mask) == h for h in planes)
        hist[n] += 1
        example.setdefault(n,(b,mask))
assert sum(hist.values()) == comb(23,8)
print("8-term multisets; contains zero, or number of punctured hyperplanes in six-layer:",
      hist, flush=True)
if hist[0]:
    print("first exception:",example[0],flush=True)

# Exact minimum of the indexed zero-six count in the 11-term fibre.
# Translate one support point to zero and send a basis of differences
# to the first r coordinate vectors. The other entries form a multiset.
ix = np.array(list(combinations(range(11),6)),dtype=np.intp)
best, arg = comb(11,6)+1, None
for r in range(5):
    seed = (0,) + tuple(1 << i for i in range(r))
    it = combinations_with_replacement(range(1 << r),11-len(seed))
    ntested = 0
    local = best + comb(11,6)
    while batch := list(islice(it,256)):
        rows = np.array([seed+tail for tail in batch],dtype=np.uint8)
        counts = (np.bitwise_xor.reduce(rows[:,ix],axis=2)==0).sum(axis=1)
        j = int(counts.argmin())
        local = min(local,int(counts[j]))
        if int(counts[j]) < best:
            best, arg = int(counts[j]), rows[j].tolist()
        ntested += len(batch)
    print("11 terms, affine rank",r,"normalized lists",ntested,"min N6",local,flush=True)
print("global min N6",best,"attained at",arg,flush=True)

# For seven terms, all seven complementary six-sums XOR to zero;
# hence at least one lies in every linear hyperplane. Verify via the
# one-bit quotient of any hyperplane, separately at every outside count.
parity_table = [(m, sum(((m-(i<m))%2)==0 for i in range(7))) for m in range(8)]
print("7 terms: (# outside H, # indexed complementary six-sums inside H):",parity_table)
assert min(v for _,v in parity_table)>0
assert all((p & q) != 0 for p in planes for q in planes)
if not hist[0] and best>0:
    print("Exhaustive certificate: B6,C6,D6 cannot be pairwise disjoint."
          " If B6,C6 both contain 0, or both omit it, they intersect"
          " (two punctured hyperplanes intersect). Otherwise their union"
          " contains a whole hyperplane, which D6 meets."
          " An intersecting pair and any zero-six of A give N18 >=",best)
```
