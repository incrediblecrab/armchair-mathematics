```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from fractions import Fraction
import networkx as nx

def submasks(mask):
    x = mask
    while True:
        yield x
        if x == 0:
            return
        x = (x - 1) & mask

def points(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]

for p, g in [(19, 4), (23, 2)]:
    D = sorted({i*i % p for i in range(1, p)})
    blocks = [sum(1 << ((i+t) % p) for i in D) for t in range(p)]
    target = 1 << len(D)

    W = {}
    for t, block in enumerate(blocks):
        for x in submasks(block):
            W[x] = W.get(x, 0) | (1 << t)

    overlaps = [a & b for a, b in combinations(blocks, 2)]
    eligible = {x for overlap in overlaps for x in submasks(overlap)}
    assert eligible == {x for x, w in W.items() if w.bit_count() >= 2}

    def multiply(x):
        return sum(1 << (i*g % p) for i in points(x))

    assert multiply(blocks[0]) == blocks[0]
    unseen = eligible.copy()
    orbits = {}
    orbit_count = 0
    while unseen:
        x = min(unseen)
        orbit = [x]
        y = multiply(x)
        while y != x:
            orbit.append(y)
            y = multiply(y)
        unseen.difference_update(orbit)
        orbit_count += 1
        if all(W[a] & W[b] for a, b in combinations(orbit, 2)):
            orbits[x] = orbit

    graph = nx.Graph()
    for x, orbit in orbits.items():
        graph.add_node(x, weight=len(orbit))
    for x, y in combinations(orbits, 2):
        if all(W[a] & W[b] for a in orbits[x] for b in orbits[y]):
            graph.add_edge(x, y)

    clique, weight = nx.max_weight_clique(graph, weight="weight")
    holes = {a for x in clique for a in orbits[x]}
    assert len(holes) == weight
    maximal = []
    for x in sorted(holes, key=int.bit_count, reverse=True):
        if not any(x & ~y == 0 for y in maximal):
            maximal.append(x)
    cert = []
    for x, y in combinations_with_replacement(maximal, 2):
        common = W[x] & W[y]
        assert common
        t = (common & -common).bit_length() - 1
        assert (x | y) & ~blocks[t] == 0
        cert.append((x, y, t))

    # Independent unrestricted upper bound, split by minimum witness count.
    two = {w for w in W.values() if w.bit_count() == 2}
    multiplicities = Counter(W[x] for x in eligible)
    bound_two = max(sum(n for v, n in multiplicities.items() if v & w)
                    for w in two)
    bound_three_plus = sum(n for v, n in multiplicities.items()
                           if v.bit_count() >= 3)
    upper = max(target, bound_two, bound_three_plus)

    print(f"p={p} multiplier={g} D={D}")
    print("block-pair intersection sizes:", dict(Counter(x.bit_count() for x in overlaps)))
    print("raw submasks, distinct eligible holes:", sum(1 << x.bit_count() for x in overlaps), len(eligible))
    print("orbits total, internally compatible, graph edges:", orbit_count, len(orbits), graph.number_of_edges())
    print("exact reduced clique weight:", weight, "orbit representatives (bitmasks):", sorted(clique))
    print("maximal holes and checked witness pairs (counts):", len(maximal), len(cert))
    print("unrestricted upper bounds for min |W| = 1, 2, >=3:", target, bound_two, bound_three_plus)
    print("full invariant optimum:", max(target, weight), "unrestricted lower/upper:", target, upper)
    print("principal density:", Fraction(target, 1 << p), "strict target:", target + 1)
    if weight > target:
        print("winning maximal holes:", [points(x) for x in maximal])
        print("witness certificate (hole masks x,y,shift):", cert)
```
