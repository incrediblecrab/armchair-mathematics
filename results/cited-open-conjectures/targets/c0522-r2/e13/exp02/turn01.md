```python
from collections import Counter
from itertools import combinations
from shutil import which
import networkx as nx

# Fibre 6*a+i has vertices 2*(6*a+i)+t. Bits 0..3 are distances
# 2,3 in hexagons 0,1 respectively; bits 4..8 are cross offsets 1..5.
def slot(p, q):
    a, i = divmod(p, 6)
    b, j = divmod(q, 6)
    if a == b:
        d = min((i-j) % 6, (j-i) % 6)
        return None if d == 1 else 2*a+d-2
    d = ((j-i) if a == 0 else (i-j)) % 6
    return None if d == 0 else 3+d

pairs = [(p, q, slot(p, q)) for p, q in combinations(range(12), 2)]
single = [(p, q, b) for p, q, b in pairs if b is not None]
assert set(b for _, _, b in single) == set(range(9))

# Enumerate all switches modulo the redundant global flip, retaining
# exactly the ones that map a rotation-invariant signature to another.
switches = set()
for f in range(0, 1 << 12, 2):
    vals = [-1]*9
    for p, q, b in single:
        t = ((f >> p) ^ (f >> q)) & 1
        if vals[b] not in (-1, t):
            break
        vals[b] = t
    else:
        switches.add(sum(t << b for b, t in enumerate(vals)))

perms = set()
for swap in (0, 1):
    for direction in (1, -1):
        def image(p):
            a, i = divmod(p, 6)
            return 6*(a ^ swap) + direction*i % 6
        perm = [-1]*9
        for p, q, b in single:
            c = slot(image(p), image(q))
            assert c is not None and perm[b] in (-1, c)
            perm[b] = c
        perms.add(tuple(perm))

def equiv(s):
    return {f ^ sum(((s >> b) & 1) << c for b, c in enumerate(perm))
            for perm in perms for f in switches}

classes = {s: equiv(s) for s in range(512) if s == min(equiv(s))}
assert sum(map(len, classes.values())) == 512
assert len(set.union(*classes.values())) == 512

def graph(s):
    g = nx.Graph()
    g.add_nodes_from(range(24))
    for p, q, b in pairs:
        for i in (0, 1):
            for j in (0, 1):
                if b is None or (i ^ j) == ((s >> b) & 1):
                    g.add_edge(2*p+i, 2*q+j)
    assert nx.is_connected(g) and set(dict(g.degree()).values()) == {14}
    return g

def edge_orbit(x, y):
    def act(v, r, h):
        p, t = divmod(v, 2)
        a, i = divmod(p, 6)
        return 2*(6*a+(i+r) % 6)+(t ^ h)
    return min(tuple(sorted((act(x,r,h), act(y,r,h))))
               for r in range(6) for h in (0,1))

hist_classes, hist_raw, min_capacity = Counter(), Counter(), Counter()
passed, failed = [], []
for s, signatures in classes.items():
    g = graph(s)
    reps = sorted({edge_orbit(x, y) for x, y in g.edges})
    assert len(reps) == 15
    capacities = []
    for x, y in reps:
        h = nx.Graph()
        for a, b in g.edges:
            if x in (a,b) or y in (a,b):
                continue
            if (g.has_edge(x,a) and g.has_edge(y,b)) or (
                g.has_edge(x,b) and g.has_edge(y,a)):
                continue
            h.add_edge(a,b)
        capacities.append(len(nx.max_weight_matching(h, maxcardinality=True)))
    n = sum(c >= 5 for c in capacities)
    hist_classes[n] += 1
    hist_raw[n] += len(signatures)
    min_capacity[min(capacities)] += len(signatures)
    (passed if n == 15 else failed).append(s)
    if signatures & {0, 511}:
        print("constant class:", s, "multiplicity:", len(signatures),
              "capacities:", list(zip(reps, capacities)))

print("rotation-invariant switch masks:", sorted(switches))
print("classes:", len(classes), "class sizes:", sorted(Counter(map(len,classes.values())).items()))
print("passing edge orbits -> class count:", sorted(hist_classes.items()))
print("passing edge orbits -> raw signature count:", sorted(hist_raw.items()))
print("minimum companion capacity -> raw signature count:", sorted(min_capacity.items()))
print("all-orbit screen survivors (canonical decimals):", passed)
print("screen rejects (canonical decimals):", failed)
print("available compiler for exact half DP:", which("c++") or which("g++"))
```
