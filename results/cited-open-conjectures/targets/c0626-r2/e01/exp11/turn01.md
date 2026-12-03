```python
from itertools import permutations
from collections import Counter, defaultdict
from math import comb

# Vertex v has coordinates (bit_0(v), ..., bit_3(v)).
V = range(16)
def vertices(mask):
    return [v for v in V if mask >> v & 1]

# Coordinate permutations and reflections preserve zero sums of length 40:
# reflecting a coordinate replaces its integer sum s by 40-s.
maps = []
for p in permutations(range(4)):
    perm = [sum(((v >> p[j]) & 1) << j for j in range(4)) for v in V]
    for flip in V:
        maps.append([1 << (u ^ flip) for u in perm])

# Pack (length, four coordinate sums) into five base-32 digits.
# Each digit before halving is at most 18, so no addition crosses fields.
W = 5
parity = sum(1 << (W*j) for j in range(5))
column = [1 + sum(((v >> j) & 1) << (W*(j+1)) for j in range(4))
          for v in V]

def heavy_screen(H):
    sums = [0]
    for v in H:
        sums += [s + column[v] for s in sums]
    options = defaultdict(dict)
    for subset, b in enumerate(sums):
        options[b & parity][b] = subset

    # Empty subset of extras. Retain one path per exact carry.
    paths = {0: ()}
    for _ in range(3):
        nxt = {}
        for c, path in paths.items():
            for b, subset in options[c & parity].items():
                nxt.setdefault((c+b) >> 1, path + (subset,))
        paths = nxt

    hits = [c for c in paths if (c & 31) == 5]
    if not hits:
        return 0, None
    path = paths[min(hits)]
    m = [sum(((subset >> i) & 1) << j for j, subset in enumerate(path))
         for i in range(9)]
    coord = [sum(t*((v >> j) & 1) for v, t in zip(H, m)) for j in range(4)]
    assert sum(m) == 40 and max(m) <= 7 and all(s % 8 == 0 for s in coord)
    return len(hits), (m, coord)

seen = set()
survivors = []
hist = Counter()
orbits = 0
example = None
for mask in range(1 << 16):
    if mask.bit_count() != 9 or mask in seen:
        continue
    H = vertices(mask)
    orbit = {sum(f[v] for v in H) for f in maps}
    assert seen.isdisjoint(orbit)
    seen.update(orbit)
    orbits += 1
    n, witness = heavy_screen(H)
    hist[n] += len(orbit)
    if n == 0:
        survivors.append((H, len(orbit)))
    elif example is None:
        example = (H, *witness)

assert len(seen) == sum(hist.values()) == comb(16, 9)
print("q=8 heavy-only screen: labeled H =", len(seen), "cube orbits =", orbits)
print("Histogram {distinct terminal carries of length 5: labeled H}:",
      dict(sorted(hist.items())))
print("Heavy-only misses: labeled =", hist[0], "orbit representatives =", len(survivors))
for H, size in survivors:
    print("MISS", H, "orbit size", size)
print("Example hit (ordered H, multiplicities, integer coordinate sums):", example)
```
