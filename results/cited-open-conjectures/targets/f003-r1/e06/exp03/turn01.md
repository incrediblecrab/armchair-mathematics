```python
from itertools import permutations, product
from collections import Counter

# 0,1,2,3 = p,q,r,s.  Symbols 4..7 name products, NOT fresh points:
# they may coincide with one another or with support points.
S = range(4)
same = ((0, 1), (1, 0), (2, 3), (3, 2))
mixed = tuple((x, y) for x in S for y in S if (x < 2) != (y < 2))
target = (4, 5, 6, 7, 2, 2, 3, 3)

def table(m):
    t = {(x, x): x for x in S}
    t.update(zip(same, range(4, 8)))
    t.update(zip(mixed, m))
    return t

def locally_possible(t):
    return (all(len({t[x, y] for x in S}) == 4 for y in S)
            and all(len({t[x, y] for y in S}) == 4 for x in S))

def relabel(m, a, b):
    g = [a, 1-a, 2+b, 3-b]
    g.extend(4 + same.index((g[x], g[y])) for x, y in same)
    d = {(g[x], g[y]): g[v] for (x, y), v in zip(mixed, m)}
    return tuple(d[i] for i in mixed)

def close(facts):
    # For a fact x*y=v, any two coordinates determine the third.
    # The only declared disequalities are between the four support points.
    parent = list(range(1 + max(max(f) for f in facts)))

    def find(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    while True:
        maps = [{}, {}, {}]
        changed = False
        for f in facts:
            x, y, v = map(find, f)
            implied = []
            if x == y or x == v or y == v:
                implied.extend(((x, y), (x, v)))
            for d, key, val in zip(maps, ((x, y), (x, v), (y, v)), (v, y, x)):
                implied.append((val, d.setdefault(key, val)))
            for i, j in implied:
                i, j = sorted((find(i), find(j)))
                if i != j:
                    if j < 4:
                        return None
                    parent[j] = i
                    changed = True
        if not changed:
            return {(find(x), find(y), find(v)) for x, y, v in facts}

def translate(facts):
    # S_z preserves every known product. In the first round this imposes
    # right distributivity on all 64 ordered triples of support points.
    vertices = sorted({i for f in facts for i in f})
    operation = {(x, y): v for x, y, v in facts}
    out = facts.copy()
    fresh = max(vertices) + 1
    for z in S:
        image = {}
        for x in vertices:
            if x == z:
                image[x] = x
            elif (x, z) in operation:
                image[x] = operation[x, z]
            else:
                image[x] = fresh
                fresh += 1
            out.add((x, z, image[x]))
        out.update((image[x], image[y], image[v]) for x, y, v in facts)
    return close(out)

matchings = sorted(set(permutations(target)))
assert len(matchings) == 10080
orbits = Counter()
for m in matchings:
    if locally_possible(table(m)):
        rep = min(relabel(m, a, b) for a, b in product(range(2), repeat=2))
        orbits[rep] += 1

print("mixed cells in order:", mixed)
print("distinct multiset matchings:", len(matchings), "(40320 with copies labeled)")
print("pass immediate row/column check:", sum(orbits.values()), "in", len(orbits), "orbits")

alive = {}
for m in sorted(orbits):
    facts = close({(x, y, v) for (x, y), v in table(m).items()})
    if facts is not None:
        alive[m] = facts

def status(stage):
    print(stage, "surviving matchings:", sum(orbits[m] for m in alive),
          "orbits:", len(alive), "largest fact set:", max(map(len, alive.values()), default=0),
          flush=True)

status("initial closure")
for depth in range(1, 5):
    if not alive:
        break
    alive = {m: f for m, old in alive.items() if (f := translate(old)) is not None}
    status("right-translation round " + str(depth))

for m in sorted(alive):
    print("unresolved representative:", m, "orbit size:", orbits[m])
```
