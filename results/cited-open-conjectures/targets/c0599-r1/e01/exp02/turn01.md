```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from math import comb

def edge(u, v):
    return tuple(sorted((u, v)))

def triple_counts(V, E):
    counts = Counter(sum(edge(u, v) in E for u, v in combinations(t, 2))
                     for t in combinations(V, 3))
    return counts[3], counts[2]  # triangles, induced 3-paths

# Explicit base witness: complement a modified K_{6,7}, then pad by K7.
V = range(13)
B = set(product(range(6), range(6, 13)))
B -= {(0, 6), (1, 6), (2, 6), (3, 7), (4, 8), (5, 9)}
B |= {(6, 7), (6, 8), (6, 9)}
F = set(combinations(V, 2)) - B
P = F | set(combinations(range(13, 20), 2))
assert all(sum(v in e for e in P) == 6 for v in range(20))
print("Explicit witness, (triangles, induced 3-paths):",
      "base complement", triple_counts(V, B), "base", triple_counts(V, F),
      "padded", triple_counts(range(20), P))

def relabel(word):
    labels = {}
    return tuple(labels.setdefault(x, len(labels)) for x in word)

for kind, ports in [('adjacent', (0, 1, 0, 2)), ('disjoint', (0, 1, 2, 3))]:
    missing = {edge(*ports[:2]), edge(*ports[2:])}
    R = set(combinations(range(7), 2)) - missing
    root_tri = triple_counts(range(7), R)[0]

    # Slot symmetries preserve both equality and adjacency of the root ports.
    def relation(i, j):
        if ports[i] == ports[j]:
            return 0
        return 1 if edge(ports[i], ports[j]) in missing else 2

    group = [p for p in permutations(range(4))
             if all(relation(i, j) == relation(p[i], p[j])
                    for i, j in combinations(range(4), 2))]
    reps = set()
    for w in product(range(4), repeat=4):
        if len(set(zip(ports, w))) == 4:  # no repeated boundary edge
            reps.add(min(relabel(w[i] for i in p) for p in group))

    rows = defaultdict(list)
    for w in sorted(reps):
        b = Counter(w)
        profile = tuple(sorted(b.values(), reverse=True))
        boundary = {(u, 7+x) for u, x in zip(ports, w)}
        marked = sorted({v for _, v in boundary})
        # Completing the marked exterior vertices maximizes crossing triangles.
        E = R | boundary | set(combinations(marked, 2))
        cross_upper = sum(all(edge(a, c) in E for a, c in combinations(t, 2))
                          for t in combinations(list(range(7)) + marked, 3)
                          if min(t) < 7 <= max(t))

        # In the exterior complement C the degree sequence is 6+b_i.
        deg = [6+b[i] for i in range(13)]
        m = sum(deg)//2
        assert m == 41
        goodman = comb(13, 3) - sum(d*(12-d) for d in deg)//2
        # For a maximum-degree v, triangles through v are e(N(v)).
        # e(N(v)) = sum_{u in N(v)} d(u) - m + e(V(C) \ N(v)).
        # Lower-bound the neighbor degree sum by the D smallest other degrees.
        others = sorted(deg)
        D = others.pop()
        tri_lower = sum(others[:D]) - m
        upper = root_tri + cross_upper + goodman - tri_lower
        rows[profile].append(upper)

    print(kind, "root triangles", root_tri)
    print("boundary multiplicities | orbits | max triangle upper bound | "
          "orbits not excluded at >=82 / at =81")
    for profile, bounds in sorted(rows.items()):
        print(profile, len(bounds), max(bounds),
              sum(u >= 82 for u in bounds), sum(u >= 81 for u in bounds))
```
