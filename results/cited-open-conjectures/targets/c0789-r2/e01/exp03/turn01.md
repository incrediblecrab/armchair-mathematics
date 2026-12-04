```python
from collections import Counter
from itertools import combinations, product
import networkx as nx

q, inf, n = 19, 19, 18
recip = [0] + [pow(x, -1, q) for x in range(1, q)]

def ratio(a, b):
    return inf if b % q == 0 else a * recip[b % q] % q

def contract(a, b, c, d):
    f = [ratio(a*x + b, c*x + d) for x in range(q)] + [ratio(a, c)]
    assert sorted(f) == list(range(20))
    out = []
    for x in range(1, q):
        y = f[x]
        while y in (0, inf):
            y = f[y]
        out.append(y - 1)
    assert sorted(out) == list(range(n))
    return tuple(out)

# Normalize the first nonzero matrix entry to 1.
source = {}
raw = 0
for k in range(4):
    for tail in product(range(q), repeat=3-k):
        a, b, c, d = (0,)*k + (1,) + tail
        if (a*d - b*c) % q:
            raw += 1
            source.setdefault(contract(a, b, c, d), (a, b, c, d))
assert raw == 6840

def inverse(p):
    r = [0]*n
    for i, j in enumerate(p):
        r[j] = i
    return tuple(r)

good = {p for p in source if all(p[p[i]] != i for i in range(n))}
inv = {p: inverse(p) for p in good}
assert set(inv.values()) == good
pairs = {min(p, inv[p]) for p in good}
assert 2*len(pairs) == len(good)
print("maps, distinct contractions, no short cycles, inverse pairs:",
      raw, len(source), len(good), len(pairs))

def scale(a):
    return tuple(a*x % q - 1 for x in range(1, q))

z, zi = scale(4), inverse(scale(4))
def advance(p):
    h = tuple(z[p[zi[i]]] for i in range(n))
    return min(h, inv[h])

seed = min(scale(2), inverse(scale(2)))
assert seed in pairs and advance(seed) == seed
remaining = pairs.copy()
orbits = []
while remaining:
    start = p = min(remaining)
    orb = []
    while p in remaining:
        remaining.remove(p)
        orb.append(p)
        p = advance(p)
    assert p == start and len(orb) in (1, 3, 9)
    orbits.append(tuple(orb))
print("orbit length -> count:", sorted(Counter(map(len, orbits)).items()))

# A common set bit is precisely a common ordered arc (i, p[i]).
def arcs(p):
    return sum(1 << (n*i + j) for i, j in enumerate(p))

masks = {p: (arcs(p), arcs(inv[p])) for p in pairs}
def compatible(p, h):
    return all((a & b).bit_count() == 1 for a in masks[p] for b in masks[h])

seed_ok = {p for p in pairs if p != seed and compatible(seed, p)}
print("individual nonseed inverse pairs compatible with seed:", len(seed_ok))
stages = Counter()
eligible = []
for orb in orbits:
    if len(orb) != 9:
        continue
    ns = sum(p in seed_ok for p in orb)
    assert ns in (0, 9)
    internal = all(compatible(p, h) for p, h in combinations(orb, 2))
    stages[ns == 9, internal] += 1
    if ns == 9 and internal:
        eligible.append(orb)
print("nine-pair orbits (seed-compatible, internally compatible) -> count:",
      sorted(stages.items()))

# Every centered path at symbol 1 must occur in a full family, since
# its 136 inverse pairs consume distinct unordered neighbor pairs there.
all_paths = set(combinations(range(2, 19), 2))
for label, available in (
    ("seed plus individual compatible pairs", seed_ok | {seed}),
    ("seed plus eligible orbits", {seed}.union(*eligible)),
):
    counts = Counter(tuple(sorted((p[0]+1, inv[p][0]+1))) for p in available)
    assert set(counts) <= all_paths
    missing = sorted(all_paths - counts.keys())
    print(label, "paths covered at 1:", len(counts), "of", len(all_paths),
          "; first missing neighbor pair:", next(iter(missing), None))

G = nx.Graph()
G.add_nodes_from(range(len(eligible)))
for i, j in combinations(G.nodes, 2):
    if all(compatible(p, h) for p in eligible[i] for h in eligible[j]):
        G.add_edge(i, j)
best = max(nx.find_cliques(G), key=len, default=[])
print("eligible orbit graph vertices, edges, clique number:",
      len(G), G.number_of_edges(), len(best))
print("maximum seeded size in the specified orbit pattern:",
      1 + 9*len(best), "inverse pairs; required: 136")

if len(best) >= 15:
    selected = {seed}.union(*(eligible[i] for i in best[:15]))
    family = sorted(selected | {inv[p] for p in selected})
    F = set(family)
    assert len(F) == 272
    hist = Counter()
    for p in family:
        todo = set(range(n))
        while todo:
            x = start = min(todo)
            length = 0
            while x in todo:
                todo.remove(x)
                length += 1
                x = p[x]
            assert x == start and length >= 3
        assert tuple(p.index(i) for i in range(n)) in F
    for p, h in combinations(family, 2):
        agree = sum(x == y for x, y in zip(p, h))
        inverse_pair = all(h[p[i]] == i for i in range(n))
        assert agree == (0 if inverse_pair else 1)
        hist[agree] += 1
    print("verified agreement histogram:", sorted(hist.items()))
    print("permutations as images of 1,...,18:")
    for p in family:
        print(*(x+1 for x in p))
```
