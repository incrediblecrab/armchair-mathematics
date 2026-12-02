```python
from itertools import combinations, product
from functools import lru_cache
import numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF

H = 64
patterns = [(a,b,c) for a,b,c in combinations(range(1,32),3)
            if not (a & b or a & c or b & c)]
assert len(patterns) == 65

# In a disjoint low-address pattern the shifts cancel in each subset sum.
# Count the high-coordinate triples with all seven tests satisfied.
x,y,z = np.ogrid[:H,:H,:H]
sums = (x,y,z,x+y,x+z,y+z,x+y+z)
coords = tuple(s % H for s in sums)
counts = {}
for w in product(range(3), repeat=3):
    i,j,k = w
    colors = (i,j,k,i+j,i+k,j+k,i+j+k)
    good = np.ones((H,H,H), dtype=bool)
    for h,v in zip(coords,colors):
        good &= (h < 63) & ((h+v) % 3 != 0)
    assert not np.any(good & (sums[-1] < H))
    counts[w] = int(np.count_nonzero(good))

totals = []
for weights in product(range(3), repeat=5):
    W = [sum(w for i,w in enumerate(weights) if r >> i & 1) % 3
         for r in range(32)]
    total = 6*sum(counts[W[a],W[b],W[c]] for a,b,c in patterns)
    totals.append((total,weights))
print("cutoff 63: exact ordered disjoint-low-address cube counts, all zero / min / max:",
      totals[0], min(totals), max(totals))
print("per unordered address pattern with fixed generator order, min / max:",
      min(counts.values()), max(counts.values()))

# For any weights choose h_i in [22,24] with h_i+W_i = 1 mod 3.
# The seven coordinates are bounded by 24 (single), 48 (pair), 8 (triple).
# To block this lift, some row cutoff must be <= its indicated bound.
# Compute the exact cheapest way to block all 65 patterns. Relative to
# 43 points per row, each cutoff bound implies an integer point deficit.
bounds = (48,24,8)
def cap(L):
    return max(sum(bool((h+w)%3) for h in range(L)) for w in range(3))
loss = [cap(H)-cap(L) for L in bounds]
roles = [[(r,1) for r in (a,b,c)] + [(r,0) for r in (a+b,a+c,b+c)]
         + [(a+b+c,2)] for a,b,c in patterns]
def var(r,level):
    return 3*(r-1)+level+1
formula = WCNF()
for edge in roles:
    formula.append([var(r,level) for r,level in edge])
for r in range(1,32):
    for level in range(3):
        if level:
            formula.append([-var(r,level),var(r,level-1)])
        formula.append([-var(r,level)], weight=loss[level]-(loss[level-1] if level else 0))
with RC2(formula) as solver:
    model = set(solver.compute())
    optimum = solver.cost
short = {r:min(bounds[i] for i in range(3) if var(r,i) in model)
         for r in range(1,32) if var(r,0) in model}
assert all(any(short.get(r,H) <= bounds[i] for r,i in edge) for edge in roles)
assert sum(cap(H)-cap(L) for L in short.values()) == optimum
print("minimum required deficit to block the 65 witnesses:", optimum,
      "one optimal cutoff cover:", sorted(short.items()))
print("disjoint-address-only upper bound at N=2048, row 0 empty / allowed, target:",
      31*cap(H)-optimum, 32*cap(H)-optimum, 1280)
```
