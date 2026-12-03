```python
from itertools import combinations, product
from collections import Counter
import math
import numpy as np

def pair_options(x, h):
    out = set()
    for dx, dy in ((1, 0), (0, 1), (1, 1)):
        for i, j in product(range(2), repeat=2):
            a = ((x - 4*dx + 8*i) % 16, (h - 4*dy + 8*j) % 16)
            b = ((a[0] + 8*dx) % 16, (a[1] + 8*dy) % 16)
            assert a != b and tuple((u+v) % 16 for u,v in zip(a,b)) == (2*x, 2*h)
            out.add(tuple(sorted((a, b))))
    assert len(out) == 6
    return sorted(out)

opts = {(x,h): pair_options(x,h) for h in range(2) for x in range(8)}

# Only labels x and x+4 in the same row can overlap.
for h in range(2):
    factors = []
    sites = [set().union(*map(set, opts[x,h])) for x in range(8)]
    for x,z in combinations(range(8), 2):
        assert z-x == 4 or sites[x].isdisjoint(sites[z])
    for x in range(4):
        factors.append(sum(set(a).isdisjoint(b) for a,b in product(opts[x,h], opts[x+4,h])))
    print("row", h, "disjoint assignment factors", factors, "product", math.prod(factors))
assert all(y % 4 == h for (x,h), choices in opts.items() for pair in choices for _,y in pair)

# For k points on the tested row, the other row can supply 16-k
# points as whole pairs. Compute all their actual sums, independent
# of the as-yet unchosen pair options.
for h,k in product(range(2), (4,8)):
    other = 1-h
    sums = {((2*sum(xs)) % 16, ((16-k)*other) % 16)
            for xs in combinations(range(8), (16-k)//2)}
    assert sums == {(s, ((16-k)*other) % 16) for s in range(0,16,2)}

# Exact projected row DP in C2 x C4: (horizontal parity, (height-h)/4).
# A mask bit 4*p+t means some distinct-point selection attains (p,t).
def move(mask,p,t):
    return sum(1 << (4*((i//4)^p) + (i+t)%4) for i in range(8) if mask >> i & 1)

shift = {(p,t): [move(m,p,t) for m in range(256)] for p,t in product(range(2),range(4))}
types = ((0,0), (2,2), (1,3))
typed = {}
for (x,h), choices in opts.items():
    bytype = {t: [] for t in types}
    for pair in choices:
        assert all(u % 2 == x % 2 and (v-h) % 4 == 0 for u,v in pair)
        bytype[tuple(sorted(((v-h)//4) % 4 for u,v in pair))].append(pair)
    assert [len(bytype[t]) for t in types] == [1,1,4]
    typed[x,h] = bytype

kept = [[], []]
rejected = [Counter(), Counter()]
for profile in product(types, repeat=8):
    dp = [1] + [0]*8
    for x,ts in enumerate(profile):
        for t in ts:
            add = shift[x%2,t]
            for j in range(8,0,-1):
                dp[j] |= add[dp[j-1]]
    for h in range(2):
        for k in (4,8):
            # Height equation: k*h + 4*t + (16-k)*(1-h) == 0 mod 16.
            target_t = (-(k*h + (16-k)*(1-h))//4) % 4
            if dp[k] >> target_t & 1:  # parity zero: whole pairs can cancel x
                rejected[h][k] += 1
                break
        else:
            kept[h].append(profile)

rows = [set(),set()]
for h in range(2):
    for profile in kept[h]:
        for choices in product(*(typed[x,h][t] for x,t in enumerate(profile))):
            points = frozenset(a for pair in choices for a in pair)
            if len(points) == 16:
                rows[h].add(points)
    print("row", h, "profiles rejected by first successful k", sorted(rejected[h].items()),
          "surviving profiles", len(kept[h]), "distinct surviving row sets", len(rows[h]))
    if len(kept[h]) <= 16:
        print("surviving profiles (0=low horizontal, 1=high horizontal, 2=mixed heights):",
              [tuple(types.index(t) for t in p) for p in kept[h]])

def counts(points):
    d = np.zeros((17,16,16), dtype=np.int64)
    d[0,0,0] = 1
    for i,(x,y) in enumerate(sorted(points)):
        k = min(i+1,16)
        d[1:k+1] += np.roll(d[:k], (x,y), axis=(1,2))
    assert int(d[16].sum()) == math.comb(len(points),16)
    return d

# Independent meet-in-the-middle certificate if an extension succeeds.
def mitm(points):
    points = sorted(points)
    parts = (points[:16],points[16:])
    tables = []
    for part in parts:
        table = Counter()
        for k in range(min(16,len(part))+1):
            for sub in combinations(part,k):
                table[k,sum(x for x,y in sub)%16,sum(y for x,y in sub)%16] += 1
        tables.append(table)
    return sum(n*tables[1][16-k,(-x)%16,(-y)%16] for (k,x,y),n in tables[0].items())

universe = set(product(range(16), repeat=2))
core_counts, extension_counts = Counter(), Counter()
for a,b in product(*rows):
    core = a | b
    assert len(core) == 32
    d = counts(core)
    z = int(d[16,0,0])
    core_counts[z] += 1
    if z:
        continue
    for x,y in universe-core:
        ext = int(d[15,(-x)%16,(-y)%16])
        extension_counts[ext] += 1
        if not ext:
            candidate = core | {(x,y)}
            independent = mitm(candidate)
            assert independent == 0 and len(candidate) == 33
            print("COUNTEREXAMPLE:", sorted(candidate), "independent D16(0):", independent)
            raise SystemExit
print("32-point cores after profile pruning: D16(0) -> count", sorted(core_counts.items()))
print("outside points on avoiding cores: D15(-w) -> count", sorted(extension_counts.items()))
print("avoiding cores", core_counts[0], "outside tests", sum(extension_counts.values()),
      "avoiding extensions", extension_counts[0])
```
