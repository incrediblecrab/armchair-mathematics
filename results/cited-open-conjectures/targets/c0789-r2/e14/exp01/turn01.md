```python
from itertools import combinations, permutations, product
from collections import Counter

V = tuple(range(1, 8))
def dot(i, j):
    return (i & j).bit_count() % 2

# Fixed core: B[i,j]=1 iff i.j=1 in F_2^3. Pin mobile row orbit j=1.
E = [(i, j) for i in V for j in V if dot(i, j)]
bit = {e: 1 << h for h, e in enumerate(E)}
holes = tuple(i for i in V if not dot(i, 1))
faces = []
for i, k in combinations(V, 2):
    common = [j for j in V if dot(i, j) and dot(k, j)]
    assert len(common) == 2
    faces.append(sum(bit[r, j] for r in (i, k) for j in common))

# Make every sign on a spanning tree positive by fixed row/column flips.
parent = list(range(15))
def root(x):
    while x != parent[x]:
        x = parent[x]
    return x

tree, free = [], []
for i, j in E:
    a, b = root(i), root(7 + j)
    if a == b:
        free.append(bit[i, j])
    else:
        parent[a] = b
        tree.append((i, 7 + j, bit[i, j]))
assert len(tree) == 13 and len(free) == 15

def normalize(m):
    flips = {1: 0}
    while len(flips) < 14:
        for a, b, q in tree:
            if a in flips:
                flips[b] = flips[a] ^ bool(m & q)
            elif b in flips:
                flips[a] = flips[b] ^ bool(m & q)
    return (m ^ sum(bit[i, j] for i, j in E if flips[i] ^ flips[7+j]), flips)

cores = []
m = 0
for n in range(1 << len(free)):
    if n:
        m ^= free[(n & -n).bit_length() - 1]
    if all((m & f).bit_count() % 2 == 1 for f in faces):
        assert normalize(m)[0] == m
        cores.append(m)
cores.sort()

# At each double cell, d = negative position minus positive position.
# All singletons and all positive endpoints of doubles can be shifted to 0
# in the pinned row. Its 48 directed triples are the only remaining data.
D = sorted(tuple((a*b) % 7 for a, b in zip(p, signs))
           for p in permutations((1, 2, 3)) for signs in product((1, -1), repeat=3))
assert len(set(D)) == 48

# Enumerate GL(3,2) relabelings fixing column 1, with their dual row maps.
maps = []
for u in V:
    for v in V:
        g = tuple((1 if j & 1 else 0) ^ (u if j & 2 else 0) ^
                  (v if j & 4 else 0) for j in range(8))
        if len(set(g)) != 8:
            continue
        r = (0,) + tuple(next(k for k in V if all(dot(k, g[j]) == dot(i, j)
                                                  for j in V)) for i in V)
        maps.append((r, g))
assert len(maps) == 24

seen, reps = set(), []
for m, d in product(cores, D):
    if (m, d) in seen:
        continue
    orbit = set()
    for r, g in maps:
        moved = sum(bit[r[i], g[j]] for i, j in E if m & bit[i, j])
        model, flips = normalize(moved)
        assert model in cores
        # The core flips extend to the indexed mobile orbits. A negative
        # cell flip interchanges the endpoints used to measure d.
        ds = {r[i]: x * (-1 if flips[r[i]] ^ flips[8] else 1)
              for i, x in zip(holes, d)}
        for unit in V[:-1]:
            orbit.add((model, tuple(unit * ds[i] % 7 for i in holes)))
    assert (m, d) in orbit and not (orbit & seen)
    seen.update(orbit)
    reps.append((m, d, len(orbit)))

assert len(seen) == len(cores)*48
print("core signs: row-major supported cells, bit 1 = negative")
print("tree-normalized cores:", cores)
print("pinned column:", 1, "double-cell row indices:", holes)
print("labeled pinned states:", len(seen), "inequivalent:", len(reps))
print("orbit size histogram:", sorted(Counter(n for _, _, n in reps).items()))
print("representatives (core mask, directed triple, orbit size):", reps)
```
