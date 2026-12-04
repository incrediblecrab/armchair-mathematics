```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
import numpy as np

def indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length() - 1
        bits ^= b

@lru_cache(None)
def tables(q):
    T = [sum(1 << x for x in t) for t in combinations(range(q), 3)]
    full = (1 << len(T)) - 1
    feasible = sum(1 << i for i in range(max(0, 6-q), 4))
    masks = tuple(m for m in range(1, 16) if m & ~feasible == 0 and m != feasible)
    rows = {m: [] for m in masks}
    for a in T:
        exact = [0]*4
        for j, b in enumerate(T):
            exact[(a & b).bit_count()] |= 1 << j
        for m in masks:
            rows[m].append(sum(exact[i] for i in indices(m)))
    reps = {}
    for j, b in enumerate(T):
        reps.setdefault((T[0] & b).bit_count(), j)
    return T, full, masks, rows, reps

def domination(q):
    T, full, masks, rows, reps = tables(q)
    orbits = {}
    a = T[0]
    for ab, j in reps.items():
        b = T[j]
        for k, c in enumerate(T):
            key = ab, (a & c).bit_count(), (b & c).bit_count(), (a & b & c).bit_count()
            orbits.setdefault(key, (j, k))
    good = set()
    for x, y, z in combinations_with_replacement(masks, 3):
        if any((rows[x][0] | rows[y][j] | rows[z][k]) == full
               for j, k in orbits.values()):
            good.update(permutations((x, y, z)))
    return good

@lru_cache(None)
def paths(q):
    T, full, masks, rows, reps = tables(q)
    def has_path(x, y, z):
        # Ordered layers A,A,B,B,C,C; x=AB, y=BC, z=AC.
        for j in reps.values():
            if j == 0:
                continue
            cpool = full ^ (rows[z][0] | rows[z][j])
            if cpool.bit_count() < 2:
                continue
            bfirst = rows[x][j] & ~rows[x][0]
            blast = list(indices(full ^ (rows[x][j] | rows[x][0])))
            for b in indices(bfirst):
                allowed = cpool & ~rows[y][b]
                if allowed.bit_count() >= 2 and any(
                    (allowed & rows[y][d]) and (allowed & ~rows[y][d]) for d in blast
                ):
                    return True
        return False

    good = set()
    for ms in combinations_with_replacement(masks, 3):
        variants = set(permutations(ms))
        if any(has_path(*v) for v in variants):
            good.update(variants)
    return good

def lookup(masks, excluded):
    return np.array([[(tuple((x, y, z)) not in excluded) for z in masks]
                     for x in masks for y in masks], dtype=bool).reshape((len(masks),)*3)

# A full pair merges two clique layers. For an empty pair, park two cops
# in the other layers: the robber cannot switch between the two remaining
# cliques, and the third cop can walk into the robber's clique.
edges = list(combinations(range(4), 2))
stars = [tuple(i for i, e in enumerate(edges) if v in e) for v in range(4)]
triangles = [tuple(i for i, e in enumerate(edges) if v not in e) for v in range(4)]
print("q  effective-partial-tuples  after-domination  after-P6  first-survivors", flush=True)
for q in range(3, 13):
    _, _, masks, _, _ = tables(q)
    d = len(masks)
    if not d:
        print(q, 0, 0, 0, [], flush=True)
        continue
    star_ok = lookup(masks, domination(q))
    tri_ok = lookup(masks, paths(min(q, 9)))
    keep = np.ones((d,)*6, dtype=bool)
    def impose(table, axes):
        keep[:] &= table.reshape(tuple(d if i in axes else 1 for i in range(6)))
    for axes in stars:
        impose(star_ok, axes)
    nd = int(keep.sum())
    for axes in triangles:
        impose(tri_ok, axes)
    count = int(keep.sum())
    examples = []
    for a in range(d):
        if len(examples) >= 5:
            break
        for loc in np.argwhere(keep[a])[:5-len(examples)]:
            examples.append(tuple(masks[i] for i in (a, *loc)))
    print(q, d**6, nd, count, examples, flush=True)
```

