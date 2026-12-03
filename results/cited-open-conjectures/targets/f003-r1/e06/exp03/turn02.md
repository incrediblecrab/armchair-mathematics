```python
from itertools import permutations, product, combinations
from collections import Counter

# Extract small, individually replayable contradictions for the surviving orbits.
S = range(4)  # p,q,r,s
same = ((0, 1), (1, 0), (2, 3), (3, 2))
mixed = tuple((x, y) for x in S for y in S if (x < 2) != (y < 2))

def table(m):
    return dict([((x, x), x) for x in S] +
                list(zip(same, range(4, 8))) + list(zip(mixed, m)))

def orbit_key(m):
    images = []
    for a, b in product(range(2), repeat=2):
        g = [a, 1-a, 2+b, 3-b]
        g += [4 + same.index((g[x], g[y])) for x, y in same]
        d = {(g[x], g[y]): g[v] for (x, y), v in zip(mixed, m)}
        images.append(tuple(d[cell] for cell in mixed))
    return min(images)

orbits = Counter()
for m in set(permutations((4, 5, 6, 7, 2, 2, 3, 3))):
    t = table(m)
    if all(len({t[x, y] for x in S}) == len({t[y, x] for x in S}) == 4 for y in S):
        orbits[orbit_key(m)] += 1
assert (len(orbits), sum(orbits.values())) == (10, 32)

def collision(t, triples):
    facts = {(x, y, v) for (x, y), v in t.items()}
    for x, y, z in triples:
        v = t[x, y]
        # w names (x*y)*z. New names carry NO disequality assumptions.
        w = t[v, z] if v < 4 else 8 + 4*(v-4) + z
        facts.update(((v, z, w), (t[x, z], t[y, z], w)))
    facts |= {(i, i, i) for f in facts for i in f}
    cls = list(range(24))
    while True:
        seen, equal = {}, set()
        for f in facts:
            a, b, c = (cls[i] for i in f)
            for k, x, y, v in ((0, a, b, c), (1, a, c, b), (2, b, c, a)):
                old = seen.setdefault((k, x, y), v)
                if old != v:
                    equal.add(tuple(sorted((old, v))))
        if not equal:
            return None
        for a, b in sorted(equal):
            i, j = sorted((cls[a], cls[b]))
            if i != j:
                cls = [i if h == j else h for h in cls]
        for a, b in combinations(S, 2):
            if cls[a] == cls[b]:
                return (a, b)

# x=y and y=z give tautologies. Try every one- and two-triple proof
# first, then shrink the full set if neither suffices.
triples = tuple((x, y, z) for x, y, z in product(S, repeat=3) if x != y and y != z)
digits = lambda seq: ''.join(map(str, seq))
print("mixed outputs | multiplicity | RD triples xyz | forced support equality")
for m, count in sorted(orbits.items()):
    t = table(m)
    core = next((c for size in (1, 2) for c in combinations(triples, size)
                 if collision(t, c) is not None), None)
    if core is None:
        core = list(triples)
        assert collision(t, core) is not None
        for triple in triples:
            trial = [v for v in core if v != triple]
            if collision(t, trial) is not None:
                core = trial
    a, b = collision(t, core)
    print(digits(m), count, ','.join(map(digits, core)), f"{a}={b}", sep=" | ")
```
