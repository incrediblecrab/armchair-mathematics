```python
from itertools import combinations, product
from collections import Counter
from math import comb

order = [sum(1 << i for i in c) for r in range(9)
         for c in combinations(range(8), r)][::-1]
groups = {}
for x in range(256):
    if x == 15 or (x.bit_count() >= 5 and (x & 15).bit_count() >= 2):
        u = 255 ^ x
        groups.setdefault(((u & 15).bit_count(), (u >> 4).bit_count()), []).append(u)
cells = sorted(groups)
weights = [len(groups[c]) for c in cells]
D = [[min((u & v).bit_count() for u in groups[c] for v in groups[d])
      for d in cells] for c in cells]
assert min((255 ^ (u | v)).bit_count() for U in groups.values()
           for V in groups.values() for u in U for v in V) == 2

# cap[t][h]: largest terminal segment cross-t-intersecting with T(h).
cap = [[256] for _ in range(3)]
neighborhood = 0
partner = [256]
for v in order:
    for t in range(3):
        first_bad = next((i for i, b in enumerate(order)
                          if (v & b).bit_count() < t), 256)
        cap[t].append(min(cap[t][-1], first_bad))
    c = 255 ^ v
    for bit in (0, 1, 2, 4, 8, 16, 32, 64, 128):
        neighborhood |= 1 << (c ^ bit)
    partner.append(256 - neighborhood.bit_count())
assert partner == cap[2]
assert cap[2][93] == 93 and cap[2][94] < 94

# Only cells 03 and 04 can exceed 93: every other cell contains a
# pair of disjoint omissions (possibly the empty omission paired with itself).
special = [i for i in range(len(cells)) if D[i][i] > 0]
assert [cells[i] for i in special] == [(0, 3), (0, 4)]
a, b = special
assert min(D[a][a], D[a][b], D[b][b]) >= 2
other = [i for i in range(len(cells)) if i not in special]
best = {}
for s, t in product(range(257), repeat=2):
    k = [0] * len(cells)
    k[a], k[b] = s, t
    for i in other:
        k[i] = min(93, cap[max(0, 2-D[i][a])][s],
                   cap[max(0, 2-D[i][b])][t])
    score = sum(w*v for w, v in zip(weights, k))
    tag = int(s > 93) + int(t > 93)
    old, count, profile = best.get(tag, (-1, 0, None))
    if score > old:
        best[tag] = (score, 1, tuple(k))
    elif score == old:
        best[tag] = (old, count+1, profile)
for tag, (score, count, k) in sorted(best.items()):
    assert all(k[j] <= cap[max(0, 2-D[i][j])][k[i]]
               for i in range(10) for j in range(10))
    print("high cells:", tag, "best:", score, "maximizers:", count, "witness:", k)

# Independent upper certificate for these same 90 traces, even for
# arbitrary Y sections. Harper bounds each partner of a size-h section
# by 256 minus the radius-one neighborhood of the initial h masks.
triple_bound = [h + 2*min(h, partner[h]) for h in range(257)]
for domain in (range(257), range(94, 257)):
    val = max(triple_bound[h] for h in domain)
    print("triple bound for largest section >=", domain.start, ":", val,
          "at", [h for h in domain if triple_bound[h] == val])

cover = [(1, ("04","20","20")), (1, ("00","12","12")),
         (2, ("21","11","02")), (4, ("03","21","20")),
         (4, ("10","12","12")), (4, ("21","01","02")),
         (14, ("21","11","12"))]
incidence = Counter()
for mult, row in cover:
    row = [tuple(map(int, c)) for c in row]
    reps = next((u,v,w) for u,v,w in product(*(groups[c] for c in row))
                if not ((u & v) or (u & w) or (v & w)))
    for c in row:
        incidence[c] += mult
    print("cover multiplicity and disjoint representative masks:", mult, reps)
# Averaging over permutations of each four-block gives weight one
# on each literal omission exactly when its cell has this incidence.
assert [incidence[c] for c in cells] == weights
print("fixed-trace upper bound:", sum(m for m,_ in cover)*max(triple_bound),
      "attained:", sum(weights)*sum(comb(8,r) for r in range(5,9)))
```
