```python
from collections import Counter
from itertools import combinations, product
from math import comb, prod

# Audit the unordered reduction independently of the order searches.
n = 20
blue_cap = sum(n - i for i in range(1, 8))
red_min = comb(n, 2) - blue_cap
deficit_cap = 8*n - 2*red_min
print("blue cap, red floor, deficit cap:", blue_cap, red_min, deficit_cap)

# H is induced by the degree-eight vertices. For a shortest odd cycle in H,
# each H vertex has at most two cycle neighbours; every other vertex has
# at most floor(g/2). Test all possible cycle lengths and deficient counts.
lengths = {g for t in range(deficit_cap + 1) for g in range(5, 21-t, 2)
           if 8*g <= 2*(20-t) + t*(g//2)}
print("possible shortest odd cycle lengths in nonbipartite H:", sorted(lengths))
assert lengths == {5}

# At length five the degree sum is 40, so each vertex has exactly two
# cycle neighbours. Index its class by the common middle of that pair.
# Classes at distance two are mutually independent.
sizes = [s for s in product(range(1, 9), repeat=5)
         if sum(s) == 20 and all(s[i] + s[(i+2)%5] <= 8 for i in range(5))]
print("possible cyclic class sizes:", sizes)
assert sizes == [(4,)*5]

# If H is bipartite, alpha <= 8 forces sides A,B of size eight and
# four deficient vertices D, all of degree seven. Enumerate every labeled
# graph on D, then the splits a[x], b[x] of each x's remaining neighbours.
D = range(4)
pairs = tuple(combinations(D, 2))
stats = Counter()
survivors = []
mask_families = Counter()

def attainable(target, masks):
    states = {(0,)*4}
    steps = [tuple((m >> x) & 1 for x in D) for m in masks]
    for _ in range(8):
        states = {q for p in states for s in steps
                  if all((q := tuple(u+v for u,v in zip(p,s)))[x] <= target[x]
                         for x in D)}
    return target in states

for code in range(64):
    ed = [p for i,p in enumerate(pairs) if code >> i & 1]
    independent = [m for m in range(16)
                   if all(not ((m >> i & 1) and (m >> j & 1)) for i,j in ed)]
    if any(all(p in ed for p in combinations(t, 2)) for t in combinations(D, 3)):
        continue
    stats["triangle-free D graphs"] += 1
    splits = []
    for x in D:
        degree = sum(x in e for e in ed)
        cap = max(m.bit_count() for m in independent if m >> x & 1)
        # a,b > 0 by alpha <= 8. An A-neighbour of x misses at least
        # b[x] vertices of B, hence needs at least b[x] independent
        # neighbours in D including x. The symmetric bound holds for a[x].
        splits.append([(a,7-degree-a) for a in range(1,cap+1)
                       if 1 <= 7-degree-a <= cap])
    if not all(splits):
        continue
    stats["D graphs admitting local splits"] += 1
    for v in product(*splits):
        a,b = map(tuple, zip(*v))
        # Both sums equal the number of missing A--B edges.
        if sum(a) != sum(b):
            continue
        stats["balanced labeled split profiles"] += 1
        def rowmasks(opposite):
            return tuple(m for m in independent
                         if all(m.bit_count() >= opposite[x] for x in D if m >> x & 1))
        ma,mb = rowmasks(b),rowmasks(a)
        mask_families[(ma,mb)] += 1
        if attainable(a,ma) and attainable(b,mb):
            survivors.append((code,a,b))
print("bipartite H:", dict(stats), "row-mask families:", dict(mask_families))
print("bipartite H survivors:", survivors)
assert not survivors

# With the parts fixed, enumerate all completions backward from the
# balanced blow-up. Use the same class labels as in both order searches:
# red at distance two, blue at distance zero or one.
red = [(i,j) for i,j in combinations(range(20),2)
       if (i//4-j//4)%5 in (2,3)]
assert len(red) == 80
nine = Counter()
for s in product(range(5), repeat=5):
    if sum(s) == 9:
        nine[sum(s[i]*s[(i+2)%5] for i in range(5))] += prod(comb(4,x) for x in s)
assert sum(nine.values()) == comb(20,9)
print("minimum red edges on a nine-set before deletions:", min(nine),
      "nine-sets attaining minimum:", nine[min(nine)])
assert min(nine) > 2

for deleted in range(3):
    categories = Counter()
    for missing in combinations(red, deleted):
        if deleted < 2:
            key = "none" if not deleted else "single"
        else:
            e,f = map(set, missing)
            u,v = ({i//4 for i in edge} for edge in (e,f))
            key = (len(u & v), len(e & f))  # shared parts, shared vertices
        categories[key] += 1
    print("deficit", 2*deleted, "fixed-part graphs:", sum(categories.values()),
          "deletion orbits:", dict(categories))
```
