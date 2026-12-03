```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil, comb, floor, prod

# Bit i represents the i-th frontier vertex from the left in a main branch.
# Each value counts the labeled patterns represented by its canonical mask.
types = {0: 1, 1: 1}
for width in (1, 2, 4):
    types = {
        a | (b << width): types[a] * types[b] * (1 if a == b else 2)
        for a, b in combinations_with_replacement(sorted(types, reverse=True), 2)
    }
assert len(types) == 21 and sum(types.values()) == 256

base = [-1, 0, 0, 0] + [v for v in range(1, 22) for _ in range(2)]
def parents(triple):
    return base + [22 + 8*j + i for j, mask in enumerate(triple)
                   for i in range(8) if mask & (1 << i) for _ in range(2)]

def complete(k):
    return tuple((1 << min(8, max(0, k - 8*j))) - 1 for j in range(3))

def distance_product(p, x):
    # Each edge contributes its descendant weight to the root's distance sum.
    s = x.copy()
    for v in range(len(p)-1, 0, -1):
        s[p[v]] += s[v]
    y = [sum(s[1:])]
    for v in range(1, len(p)):
        y.append(y[p[v]] + s[0] - 2*s[v])
    return y

def bounds(triple, m=32):
    p = parents(triple)
    x = [1] * len(p)
    for _ in range(m):
        x = distance_product(p, x)
    y = distance_product(p, x)
    ratios = [Fraction(a, b) for a, b in zip(y, x)]
    return min(ratios), max(ratios)

groups = defaultdict(dict)
labeled = Counter()
for t in combinations_with_replacement(sorted(types, reverse=True), 3):
    k = sum(mask.bit_count() for mask in t)
    groups[k][t] = bounds(t)
    permutations = (1, 3, 6)[len(set(t)) - 1]
    labeled[k] += permutations * prod(types[a] for a in t)
assert sum(map(len, groups.values())) == 1771
assert all(labeled[k] == comb(24, k) and complete(k) in groups[k] for k in range(25))

S = 10**8
def grid(lo, hi):
    return floor(S*lo), ceil(S*hi)

larger, smaller, unresolved = 0, [], []
gaps = []
for k in range(25):
    c = complete(k)
    lc, uc = groups[k][c]
    for t, (lt, ut) in groups[k].items():
        if t == c:
            continue
        if lt > uc:
            larger += 1
        elif ut < lc:
            smaller.append((k, t, grid(lt, ut), c, grid(lc, uc), (ut + lc)/2))
        else:
            unresolved.append((k, t))
        gaps.append((lt - uc, ut - lc, k, t))

print("m=32; all grid endpoints are integers divided by", S)
print("rooted triples by k=0..24:", [len(groups[k]) for k in range(25)])
print("strictly larger / strictly smaller / unresolved:", larger, len(smaller), len(unresolved))
if smaller:
    print("first counterexample (k, T masks, T interval, C masks, C interval, exact separator):", smaller[0])
if unresolved:
    print("overlaps:", unresolved[:30])
print("global minimum noncomplete gap interval:",
      grid(min(g[0] for g in gaps), min(g[1] for g in gaps)))
best = min(gaps, key=lambda g: g[1])
print("smallest gap upper bound attained at (k, masks):", best[2:], "gap interval:", grid(*best[:2]))

k = 12
c = complete(k)
print("n=70 complete masks and radius interval:", c, grid(*groups[k][c]))
others = [b for t, b in groups[k].items() if t != c]
print("n=70 minimum noncomplete radius interval:",
      grid(min(b[0] for b in others), min(b[1] for b in others)))
allocations = defaultdict(list)
for t, (lo, hi) in groups[k].items():
    allocation = tuple(sorted((a.bit_count() for a in t), reverse=True))
    allocations[allocation].append((lo, hi, t))
print("n=70: allocation, number of types, interval for minimum radius, masks with best upper bound")
for allocation, rows in sorted(allocations.items(), reverse=True):
    print(allocation, len(rows), grid(min(r[0] for r in rows), min(r[1] for r in rows)),
          min(rows, key=lambda r: r[1])[2])
```
