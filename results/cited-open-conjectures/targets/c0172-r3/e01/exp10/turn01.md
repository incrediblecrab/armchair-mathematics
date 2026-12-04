```python
from functools import lru_cache
from itertools import combinations, product

P = frozenset(range(4))

def adjacency(vertices, edges):
    g = {v: set() for v in vertices}
    for x, y in edges:
        assert x != y
        g[x].add(y)
        g[y].add(x)
    return g

def deficit(g, c, vertices):
    return sum(max(0, min(len(g[v]), 3) - len({c[w] for w in g[v]}))
               for v in vertices)

def guard(g, c, face):
    used = {c[v] for v in face}
    assert len(used) == 3, (face, used)
    h = len(g)
    g[h] = set(face)
    c[h], = P - used
    for v in face:
        g[v].add(h)
    return h

# All labeled polygon triangulations, rooted at the fixed edge (0,n-1).
# The root triangle is listed first; each later triangle introduces its pivot.
@lru_cache(None)
def triangulations(lo, hi):
    if hi == lo + 1:
        return ((),)
    return tuple(((lo, k, hi),) + left + right
                 for k in range(lo + 1, hi)
                 for left in triangulations(lo, k)
                 for right in triangulations(k, hi))

print("polygon: n, triangulations, worst total deficit")
for n in range(3, 13):
    worst = 0
    for faces in triangulations(0, n - 1):
        a, b, d = faces[0]
        c = {a: 1, b: 2, d: 3}
        opposite = {(a, b): d, (b, d): a}
        for a, b, d in faces[1:]:
            p = opposite[a, d]
            c[b], = P - {c[a], c[d], c[p]}
            opposite[a, b], opposite[b, d] = d, a
        g = adjacency(range(n), (e for f in faces for e in combinations(f, 2)))
        worst = max(worst, deficit(g, c, g))
    print(n, len(triangulations(0, n - 1)), worst)

# Pentagonal band convention: a0 fans over b0,...,b4; b0 fans over
# a1,a2,a3,a4,a0. The two remaining triangles meet along a1-b4.
def cycle(v):
    return [(v[i-1], v[i]) for i in range(len(v))]

rim = list(range(5))
outer = list(range(5, 10))
proper_rims = [r for r in product(range(4), repeat=5)
               if all(r[x] != r[y] for x, y in cycle(rim))]
cap_count = cap_worst = band_count = band_worst = 0
for r in proper_rims:
    for hub in P - set(r):
        g = adjacency(range(6), cycle(rim) + [(5, v) for v in rim])
        c = dict(enumerate(r + (hub,)))
        for x, y in cycle(rim):
            guard(g, c, (x, y, 5))
        cap_count += 1
        cap_worst = max(cap_worst, deficit(g, c, g))
    for rot in range(5):
        a = rim[rot:] + rim[:rot]
        b = outer
        A, B = r[a[0]], r[a[1]]
        for C in P - {A, B}:
            D, = P - {A, B, C}
            c = dict(enumerate(r + (C, D, B, C, D)))
            g = adjacency(range(10), cycle(a) + cycle(b) +
                          [(a[0], v) for v in b] + [(b[0], v) for v in a] +
                          [(a[1], b[4])])
            guard(g, c, (a[0], a[1], b[4]))
            guard(g, c, (a[1], b[4], b[0]))
            assert all(c[x] != c[y] for x, y in cycle(b))
            band_count += 1
            band_worst = max(band_worst, deficit(g, c, set(g) - set(a)))
print("cap: states, worst deficit:", cap_count, cap_worst)
print("band: proper input rims, transitions, worst new-vertex deficit:",
      len(proper_rims), band_count, band_worst)

# Paths include their endpoints u_i and u_{i+1}. Only the internal path
# vertices and pole must be certified here; endpoints also belong to the core.
for name, path in (("defect", (3, 2, 0)), ("ordinary", (0, 2, 3, 0)),
                   ("closing", (0, 0, 2, 3))):
    k = len(path)
    c = dict(enumerate(path + (1,)))
    g = adjacency(range(k + 1), [(i, i + 1) for i in range(k - 1)] +
                  [(k, i) for i in range(k)])
    vertices = [k] + list(range(1, k - 1))
    print(name, "pole then internal open-neighborhood palettes:",
          [sorted({c[w] for w in g[v]}) for v in vertices],
          "deficit", deficit(g, c, vertices))

# Exact link condition to check on the collar core, independent of its size.
# A guard's neighbors are precisely the three vertices of its core triangle.
print("recolored u0: other two colors, resulting guard deficit")
for x, y in combinations((1, 2, 3), 2):
    print((x, y), 3 - len({3, x, y}))
```
