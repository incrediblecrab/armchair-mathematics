```python
from itertools import combinations
from collections import Counter
from math import comb

# 0=a, 1=b, 2=c, 3=d. The private wings are 4..9 and 10..15.
# The shared path vertex can be at positions 0..3 up to reversal.
L, R = tuple(range(4, 10)), tuple(range(10, 16))
pairs = tuple(combinations(range(16), 2))

def template(centers, shared, wing, pos):
    path = wing[:pos] + (shared,) + wing[pos:]
    edges = [*combinations(centers, 2), *((c, v) for c in centers for v in path),
             *zip(path, path[1:])]
    return {tuple(sorted(e)) for e in edges}

hist = Counter()
for i in range(4):
    for j in range(4):
        seed = template((0, 1, 2), 3, L, i) | template((1, 2, 3), 0, R, j)
        assert len(seed) == 54
        extras = [e for e in pairs if e not in seed]
        # An L vertex is clean if it has no neighbor in R or at d.
        # An R vertex is clean if it has no neighbor in L or at a.
        # Internal wing chords do not spoil cleanliness.
        def spoiled(e):
            u, v = e
            mask = 0
            if u in L and v in R:
                mask = (1 << u) | (1 << v)
            elif u == 3 and v in L or u == 0 and v in R:
                mask = 1 << v
            return mask
        bad0 = 0
        for e in seed:
            bad0 |= spoiled(e)
        lm, rm = sum(1 << v for v in L), sum(1 << v for v in R)
        masks = list(map(spoiled, extras))
        for h in range(4):
            for additions in combinations(masks, h):
                bad = bad0
                for m in additions:
                    bad |= m
                hist[h, (lm & ~bad).bit_count() * (rm & ~bad).bit_count()] += 1

for h in range(4):
    row = {p: n for (q, p), n in sorted(hist.items()) if q == h}
    assert sum(row.values()) == 16 * comb(66, h)
    print("extra edges:", h, "seeds:", sum(row.values()),
          "min/max clean cross nonedges:", (min(row), max(row)),
          "seeds with none:", row.get(0, 0))

# For any clean cross pair its common neighborhood, before choosing links
# at x,y, is exactly {b,c}. Enumerate all link decisions relevant to its
# common K4 (the other link bits cannot affect this test).
u, v, b, c, x, y = 4, 10, 1, 2, 16, 17
fixed = {tuple(sorted(e)) for e in [(b,c),(b,u),(b,v),(c,u),(c,v)]}
bits = [(z,w) for z in (u,v,b,c) for w in (x,y)] + [(x,y)]
def edge(p,q): return tuple(sorted((p,q)))
survivors = []
for m in range(1 << len(bits)):
    E = fixed | {edge(*e) for t,e in enumerate(bits) if m >> t & 1}
    common = [w for w in (b,c,x,y) if edge(w,u) in E and edge(w,v) in E]
    if any(all(edge(p,q) in E for p,q in combinations(C,2))
           for C in combinations(common,4)):
        survivors.append(m)
print("local link patterns allowing a common K4:", survivors, "out of", 1 << len(bits))
print("patterns allowing a common K4 without making b,c universal:",
      sum(not all(m >> bits.index((z,w)) & 1 for z in (b,c) for w in (x,y))
          for m in survivors))
print("benchmark:", comb(4, 2) + 4*14 + (14 - 14//14))
```
