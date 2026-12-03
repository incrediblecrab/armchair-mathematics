```python
from collections import Counter
from itertools import combinations
from math import comb

p = 23

def slope(P, Q):
    dx, dy = (Q[0] - P[0]) % p, (Q[1] - P[1]) % p
    assert dx or dy
    return dy * pow(dx, -1, p) % p if dx else p

def fiber_charges(points):
    charges = {}
    for (P, w), (Q, v) in combinations(points, 2):
        h = slope(P, Q)
        charges[h] = max(charges.get(h, 0), min(p, w + v - 1))
    return charges

# In both surviving profiles choose two rays with weights (3,3).
# Independent axis scalings send a chosen fiber on each to e1 and e2.
cross_masks = Counter()
for t in range(2, p):
    for u in range(2, p):
        pts = [((0, 0), 3), ((1, 0), 3), ((t, 0), 3),
               ((0, 1), 3), ((0, u), 3)]
        charges = fiber_charges(pts)
        assert charges.pop(0) == charges.pop(p) == 5
        assert set(charges.values()) == {5}
        cross_masks[sum(1 << h for h in charges)] += 1

print("Normalized heavy prefixes by number of cross-slopes:",
      sorted(Counter({k: sum(v for mask, v in cross_masks.items()
                             if mask.bit_count() == k)
                      for k in {m.bit_count() for m in cross_masks}}).items()))

# Of the remaining three rays, one is distinguished (weight profile
# (3,3) or (2,2)); the other two have the same profile.
free = range(1, p)
placements = [(1 << d, (1 << i) | (1 << j))
              for d in free for i, j in combinations(free, 2) if d not in (i, j)]
assert len(placements) == 22 * comb(21, 2)

for W in [((3,3), (3,3), (3,3), (1,), (1,)),
          ((3,3), (3,3), (2,2), (1,1), (1,1))]:
    base = [max(3 + max(ws) - 1, (3 + sum(ws) + 2)//2) for ws in W]
    inside = 1 + sum(base)
    n = 1 + sum(map(len, W))
    outside_min = max(0, (n + 4)//2 - len(W))
    bounds = Counter()
    for mask, multiplicity in cross_masks.items():
        for distinguished, lights in placements:
            d = (mask & distinguished).bit_count()
            l = (mask & lights).bit_count()
            ext = mask.bit_count() - d - l
            # Merge, rather than add, the two lower bounds for each direction.
            cost = (inside + d * max(0, 5 - base[2]) + l * max(0, 5 - base[3])
                    + 5 * ext + max(0, outside_min - ext))
            bounds[cost] += multiplicity
    assert sum(bounds.values()) == (p-2)**2 * len(placements)
    print("profile:", W, "inside:", inside, "required outside slopes:", outside_min)
    print("prefixes:", sum(bounds.values()), "minimum bound:", min(bounds),
          "at minimum:", bounds[min(bounds)], "extendible at <=23:",
          sum(v for k, v in bounds.items() if k <= 23))
    print("bound histogram:", sorted(bounds.items()))
```
