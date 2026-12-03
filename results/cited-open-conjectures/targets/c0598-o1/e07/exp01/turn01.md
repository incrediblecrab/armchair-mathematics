```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import json, tempfile

# A label's mask records which cyclically ordered triples contain it.
# The two endpoint triples each contribute exactly three label masks,
# including zero masks for endpoint labels not used on the cycle.
def enumerate_types(m):
    full = (1 << m) - 1
    bits = tuple(1 << i for i in range(m))
    def rotate(x):
        return ((x << 1) & full) | (x >> (m - 1))
    independent = [x for x in range(full + 1) if not x & rotate(x)]
    sides = [s for s in combinations_with_replacement(independent, 3)
             if s[0] | s[1] | s[2] == full and not s[0] & s[1] & s[2]]
    maps = []
    for sign in (-1, 1):
        for shift in range(m):
            maps.append([sum(1 << ((shift + sign*i) % m) for i in range(m)
                             if x & bits[i]) for x in range(full + 1)])

    def partitions(x):
        if not x:
            yield ()
        else:
            for z in independent:
                if z & (x & -x) and (z & x) == z:
                    for tail in partitions(x ^ z):
                        yield (z,) + tail
    parts = {x: list(partitions(x)) for x in range(full + 1)}
    nonedges = [bits[i] | bits[j] for i, j in combinations(range(m), 2)
                if (j-i) not in (1, m-1)]
    seen = set()
    for a, b in combinations_with_replacement(sides, 2):
        ab = a + b
        degrees = [sum(bool(x & bit) for x in ab) for bit in bits]
        if max(degrees) > 3:
            continue
        missing = sum(bit for bit, d in zip(bits, degrees) if d == 2)
        for out in parts[missing]:
            cols = ab + out
            if not all(any((x & p) == p for x in cols) for p in nonedges):
                continue
            rows = tuple(sum(1 << j for j, x in enumerate(cols) if x & bit)
                         for bit in bits)
            if len(set(rows)) != m:
                continue
            key = (a, b, tuple(sorted(out)))
            if key in seen:
                continue
            orbit = set()
            for f in maps:
                u, v = sorted((tuple(sorted(f[x] for x in a)),
                               tuple(sorted(f[x] for x in b))))
                orbit.add((u, v, tuple(sorted(f[x] for x in out))))
            seen.update(orbit)
            u, v, w = min(orbit)
            c = u + v + w
            ring = [sum(1 << j for j, x in enumerate(c) if x & bit) for bit in bits]
            assert all(t.bit_count() == 3 and t & 7 and t & 56 for t in ring)
            assert all((ring[i] & ring[j] == 0) == ((j-i) in (1, m-1))
                       for i, j in combinations(range(m), 2))
            yield [7, 56] + ring

types = []
for m in (4, 5, 6):
    group = sorted(enumerate_types(m))
    hist = Counter(max(t).bit_length() for t in group)
    print("C%d: %d types; by total labels %s; realizable on [9]: %d" %
          (m, len(group), sorted(hist.items()), sum(n for q,n in hist.items() if q <= 9)))
    types.extend(group)

with tempfile.NamedTemporaryFile(mode="w", prefix="rooted_triple_types_", suffix=".json",
                                 delete=False) as f:
    json.dump(types, f)
    print("type file:", f.name)
```
