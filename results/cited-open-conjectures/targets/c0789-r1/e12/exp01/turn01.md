```python
from itertools import permutations, combinations
from collections import Counter

def compose(g, h):
    return tuple(g[i] for i in h)

def inverse(g):
    return tuple(g.index(i) for i in range(len(g)))

A5 = [g for g in permutations(range(5))
      if sum(x > y for i, x in enumerate(g) for y in g[i+1:]) % 2 == 0]
identity = tuple(range(5))
D = [g for g in A5 if g != identity and compose(g, g) == identity]
assert len(A5) == 60 and len(D) == 15
G = [(0,) + tuple(1 + D.index(compose(compose(g, d), inverse(g))) for d in D)
     for g in A5]

def pair(i, j):
    return (i, j) if i < j else (j, i)

E = list(combinations(range(16), 2))
idx = {e: i for i, e in enumerate(E)}
bit = {e: 1 << i for e, i in idx.items()}
def indices(mask):
    while mask:
        q = mask & -mask
        yield q.bit_length() - 1
        mask ^= q

edge_maps = [tuple(bit[pair(g[x], g[y])] for x, y in E) for g in G]
unseen = set(combinations(range(1, 16), 2))
pair_orbits = []
while unseen:
    x, y = min(unseen)
    orb = {pair(g[x], g[y]) for g in G}
    pair_orbits.append((len(orb), x, y))
    unseen -= orb
pair_orbits.sort()
print("neighbor-pair orbits (size, representative endpoints):", pair_orbits)
assert [n for n, _, _ in pair_orbits] == [15, 30, 30, 30]

_, a, b = pair_orbits[0]
c = 1 + D.index(compose(D[a-1], D[b-1]))
H = [g for g in G if pair(g[a], g[b]) == (a, b)]
fixed = {v for v in range(16) if all(g[v] == v for g in H)}
assert len(H) == 4 and fixed == {0, a, b, c}
free = set(range(16)) - fixed
assert all(len({g[v] for g in H}) == 4 for v in free)
core = sum(bit[pair(x, y)] for x, y in [(0,a), (a,c), (c,b), (b,0)])

# Each invariant completion is a subset of whole H-orbits of free edges.
todo = set(combinations(sorted(free), 2))
pieces = []
while todo:
    x, y = min(todo)
    orb = {pair(g[x], g[y]) for g in H}
    todo -= orb
    increments = Counter(v for e in orb for v in e)
    pieces.append((sum(bit[e] for e in orb), tuple(increments.items())))
print("free-edge orbit sizes:", dict(sorted(Counter(m.bit_count() for m, _ in pieces).items())))

degree = [0] * 16
def seeds(i=0, mask=core):
    if i == len(pieces):
        if all(degree[v] == 2 for v in free):
            yield mask
        return
    m, inc = pieces[i]
    yield from seeds(i + 1, mask)
    if all(degree[v] + d <= 2 for v, d in inc):
        for v, d in inc:
            degree[v] += d
        yield from seeds(i + 1, mask | m)
        for v, d in inc:
            degree[v] -= d

# Rows are pencil blocks followed by factors. Column 120 is the pencil point.
pencil = [(1 << 120) | sum(bit[e] for e in E if v in e) for v in range(16)]
def signing_ranks(rows):
    # Every individual flag gets a distinct variable, including translated flags.
    flags = []
    nvar = 0
    for row in rows:
        f = {}
        for j in indices(row):
            nvar += 1
            f[j] = 1 << nvar
        flags.append(f)
    pivots = {}
    inconsistent = False
    for i, row in enumerate(rows):
        for j in range(i):
            common = row & rows[j]
            assert common.bit_count() == 2
            x, y = indices(common)
            eq = 1 ^ flags[i][x] ^ flags[i][y] ^ flags[j][x] ^ flags[j][y]
            while eq > 1:
                k = eq.bit_length() - 1
                if k not in pivots:
                    pivots[k] = eq
                    break
                eq ^= pivots[k]
            if eq == 1:
                inconsistent = True
    return len(pivots), len(pivots) + int(inconsistent)

counts = Counter()
ranks = Counter()
survivors = []
best_bad = None
for seed in seeds():
    counts["seeds"] += 1
    assert seed.bit_count() == 16
    edges = tuple(indices(seed))
    factors = sorted({sum(m[i] for i in edges) for m in edge_maps})
    if len(factors) != 15:
        continue
    counts["15 distinct factors"] += 1
    bad = sum((x & y).bit_count() != 2 for x, y in combinations(factors, 2))
    best_bad = bad if best_bad is None else min(bad, best_bad)
    if bad:
        continue
    counts["all intersections two"] += 1
    r, ra = signing_ranks(pencil + factors)
    ranks[r, ra] += 1
    if r == ra:
        counts["partial XOR consistent"] += 1
        survivors.append(seed)

assert counts["seeds"] == 901
print("commuting core (u,a,ab,b):", (0, a, c, b))
print("stage counts:", [(k, counts[k]) for k in
      ("seeds", "15 distinct factors", "all intersections two", "partial XOR consistent")])
print("minimum failing factor pairs out of 105:", best_bad)
print("histogram (coefficient rank, augmented rank):", sorted(ranks.items()))
print("surviving seed masks (hex, lexicographic K16 edge order):",
      [hex(m) for m in sorted(survivors)])
```
