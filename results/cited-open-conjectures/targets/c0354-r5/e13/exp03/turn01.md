```python
from itertools import combinations, product
from math import comb
import numpy as np

# Bit i represents coordinate i+1. On a fixed rank, combinations are
# in the paper's simplicial order; reversing gives terminal segments.
order = np.array([sum(1 << i for i in c) for r in range(9)
                  for c in combinations(range(8), r)][::-1], dtype=np.int16)
pc = np.array([m.bit_count() for m in range(256)], dtype=np.int16)

def pair_minima(masks):
    raw = pc[masks[:, None] & masks[None, :]]
    out = np.full((257, 257), 9, dtype=np.int16)  # empty sections impose no constraint
    out[1:, 1:] = np.minimum.accumulate(np.minimum.accumulate(raw, axis=0), axis=1)
    return out

Yomit = pair_minima(order)
Ytake = pair_minima(255 ^ order)
assert Yomit[93, 93] == 2 and Yomit[94, 94] < 2

groups = {}
for x in range(256):
    if x == 15 or (x.bit_count() >= 5 and (x & 15).bit_count() >= 2):
        u = 255 ^ x
        groups.setdefault(((u & 15).bit_count(), (u >> 4).bit_count()), []).append(u)
cells = sorted(groups)
w = [len(groups[c]) for c in cells]
assert len(cells) == 10 and sum(w) == 90
assert w == [comb(4, a) * comb(4, b) for a, b in cells]

D, I = {}, {}
pairs = list(combinations(range(10), 2)) + [(i, i) for i in range(10)]
for i, (a, b) in enumerate(cells):
    for j, (c, d) in enumerate(cells):
        uv = list(product(groups[cells[i]], groups[cells[j]]))
        D[i,j] = max(0, a+c-4) + max(0, b+d-4)
        assert D[i,j] == min((u & v).bit_count() for u, v in uv)
        I[i,j] = min((255 ^ (u | v)).bit_count() for u, v in uv)
assert min(I.values()) >= 2

menu = (94, 110, 128, 145, 163, 200, 256)
cap = {(h, d): max(k for k in range(94) if d + Yomit[h, k] >= 2)
       for h in menu for d in set(D.values())}
labels = np.array(list(product(range(3), repeat=10)), dtype=np.int8)
profiles = {}
for h, g in combinations(menu, 2):
    sizes = np.array([0, h, g], dtype=np.int16)[labels]  # 0 denotes an undecided low
    ok = np.ones(len(sizes), dtype=bool)
    for i in range(10):
        v = sizes[:, i]
        ok &= D[i,i] + Yomit[v, v] >= 2
    for row in sizes[ok]:
        high = {i: int(v) for i, v in enumerate(row) if v}
        if any(D[i,j] + Yomit[v,t] < 2 for i,v in high.items() for j,t in high.items()):
            continue
        k = tuple(high[i] if i in high else
                  min((cap[v, D[i,j]] for j,v in high.items()), default=93)
                  for i in range(10))
        if k not in profiles:
            active = [(i,j) for i,j in pairs if k[i] and k[j]]
            common = min(I[i,j] + int(Ytake[k[i],k[j]]) for i,j in active)
            omitted = min(D[i,j] + int(Yomit[k[i],k[j]]) for i,j in active)
            assert min(common, omitted) >= 2
            profiles[k] = (sum(n*v for n,v in zip(w,k)), common, omitted)

def katona(m):
    a = m - m % 2
    return (1 << (m-a)) * sum(comb(a,r) for r in range((a+2)//2, a+1))

splits = [katona(m)*katona(16-m) for m in range(2, 15)]
print("cells and weights:", list(zip(cells, w)))
print("product sizes for first block 2..14:", splits)
print("assignments examined:", comb(len(menu),2)*len(labels),
      "distinct feasible maximally filled profiles:", len(profiles))
for h in (93,) + menu:
    group = [k for k in profiles if max(k) == h]
    if group:
        best = max(profiles[k][0] for k in group)
        winners = [k for k in group if profiles[k][0] == best]
        print("largest section", h, "best size", best, "number of maximizers", len(winners),
              "example", winners[0], "min common/min omitted", profiles[winners[0]][1:])
print("high size -> low caps for 0,1,2 common X omissions:",
      {h: tuple(cap[h,d] for d in (0,1,2)) for h in menu})
```
