```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import networkx as nx

FULL = (1 << 20) - 1

def shift(mask, t):
    return ((mask << t) | (mask >> (20 - t))) & FULL

# Bit x represents the CRT point (x mod 4, x mod 5).
holes = [sum(parts) for parts in product(
    *[[0] + [1 << x for x in range(i, 20, 4)] for i in range(4)]
)]
assert len(set(holes)) == 1296

def color_bound(pool, weights):
    # Masks in each class are disjoint, so a clique takes at most one.
    unions = []
    bound = 0
    for m in sorted(pool, key=lambda m: (-weights[m], -m.bit_count(), m)):
        for i, union in enumerate(unions):
            if not (union & m):
                unions[i] |= m
                break
        else:
            unions.append(m)
            bound += weights[m]  # First weight in the class is its maximum.
    return bound

def run(e, u, v):
    a = (0, 0, u, v)
    D = sum(1 << x for x in range(20)
            if (x % 5 - a[x % 4]) % 5 in (0, e[x % 4]))
    assert D.bit_count() == 8
    translates = [shift(D, t) for t in range(20)]
    masks = [sum(1 << t for t, d in enumerate(translates) if (h & d) == h)
             for h in holes]
    weights = Counter(masks)
    weights.pop(0, None)
    assert all(sum(w for m, w in weights.items() if m & (1 << t)) == 81
               for t in range(20))

    # Anchor at a selected mask of minimum cardinality. Translating the
    # anchor to its orbit representative does not require an invariant family.
    cases = []
    for c in sorted(weights):
        orbit = {shift(c, t) for t in range(20)}
        if c != min(orbit):
            continue
        assert all(weights[m] == weights[c] for m in orbit)
        pool = [m for m in weights if (m & c) and m.bit_count() >= c.bit_count()]
        cases.append((color_bound(pool, weights), sum(weights[m] for m in pool), pool))

    best = [m for m in weights if m & 1]
    value = sum(weights[m] for m in best)
    print("e,uv =", e, (u, v), "covered holes =", sum(weights.values()),
          "distinct nonempty masks =", len(weights), "anchor orbits =", len(cases),
          "neighborhood upper =", max(case[1] for case in cases),
          "color upper =", max(case[0] for case in cases), flush=True)

    for upper, _, pool in sorted(cases, key=lambda case: -case[0]):
        if upper <= value:
            break
        graph = nx.Graph()
        graph.add_nodes_from((m, {"weight": weights[m]}) for m in pool)
        graph.add_edges_from((m, k) for m, k in combinations(pool, 2) if m & k)
        clique, w = nx.algorithms.clique.max_weight_clique(graph, weight="weight")
        if w > value:
            best, value = clique, w

    selected = set(best)
    witness = [h for h, m in zip(holes, masks) if m in selected]
    assert len(witness) == value
    assert all(any(((h | k) & d) == (h | k) for d in translates)
               for h, k in combinations_with_replacement(witness, 2))
    print("exact restricted maximum =", value, "reaches 257 =", value >= 257,
          flush=True)
    if value > 81:
        print("D in Z20 =", [x for x in range(20) if D & (1 << x)],
              "selected masks (bit t = shift by t in Z20) =", sorted(selected),
              flush=True)

for e in ((1, 1, 2, 2), (1, 2, 1, 2)):
    for u, v in ((0, 0), (0, 1), (1, 3)):
        run(e, u, v)
```
