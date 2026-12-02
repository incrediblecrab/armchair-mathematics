```python
from collections import Counter
from itertools import combinations, permutations
import networkx as nx
from pysat.solvers import Glucose4

pairs = list(combinations(range(1, 6), 2))
old_edges = [(i, j) for i, j in combinations(range(10), 2)
             if set(pairs[i]).isdisjoint(pairs[j])]
neighbors = [sorted(j if i == v else i for i, j in old_edges if v in (i, j))
             for v in range(10)]
assert len(old_edges) == 15 and all(len(ns) == 3 for ns in neighbors)

actions = [[pairs.index(tuple(sorted((p[a-1], p[b-1])))) for a, b in pairs]
           for p in permutations(range(1, 6))]
orbits = {}
covered = set()
for mask in range(1, 1024):
    if mask not in covered:
        orbit = {sum(1 << p[v] for v in range(10) if mask & (1 << v))
                 for p in actions}
        assert mask == min(orbit) and covered.isdisjoint(orbit)
        orbits[mask] = len(orbit)
        covered.update(orbit)
assert len(orbits) == 33 and covered == set(range(1, 1024))

def replacement(mask):
    selected = [v for v in range(10) if mask & (1 << v)]

    def end(v, w):
        return 6*v + (2 + neighbors[v].index(w) if v in selected else 0)

    # Certificate order: the 15 old edges, then (copy, center, neighbor)
    # in lexicographic order. Center indices are 0 and 1.
    edges = [(end(v, w), end(w, v)) for v, w in old_edges]
    edges += [(6*v+c, end(v, w)) for v in selected
              for c in range(2) for w in neighbors[v]]
    graph = nx.Graph()
    graph.add_edges_from(edges)
    assert nx.is_connected(graph) and all(d == 3 for _, d in graph.degree())
    assert len(graph) == 10 + 4*len(selected)
    assert graph.number_of_edges() == len(edges) == 15 + 6*len(selected)
    return graph, edges

def color(graph, edges):
    line = nx.line_graph(graph)
    index = {frozenset(e): i for i, e in enumerate(edges)}
    def var(i, c):
        return 6*i + c + 1

    with Glucose4() as sat:
        for i in range(len(edges)):
            sat.add_clause([var(i, c) for c in range(6)])
            for a, b in combinations(range(6), 2):
                sat.add_clause([-var(i, a), -var(i, b)])
        for e in line:
            i = index[frozenset(e)]
            for f, d in nx.single_source_shortest_path_length(line, e, cutoff=2).items():
                j = index[frozenset(f)]
                if i < j:
                    for c in range(0 if d == 1 else 2, 6):
                        sat.add_clause([-var(i, c), -var(j, c)])
        if not sat.solve():
            return None
        positive = {x for x in sat.get_model() if x > 0}

    colors = []
    for i in range(len(edges)):
        c, = [c for c in range(6) if var(i, c) in positive]
        colors.append(c)

    # Independent certificate check on the original graph, without the CNF
    # or the line graph: disjoint endpoints, and no extra induced edges.
    for c in range(6):
        group = [e for e, k in zip(edges, colors, strict=True) if k == c]
        endpoints = {v for e in group for v in e}
        assert len(endpoints) == 2*len(group)
        if c >= 2:
            assert graph.subgraph(endpoints).number_of_edges() == len(group)
    return ''.join(map(str, colors))

counts = Counter()
labeled_sat = 0
unverified = []
print("mask(decimal) replacements orbit_size coloring(0,1 ordinary; 2-5 induced)", flush=True)
for mask, size in orbits.items():
    graph, edges = replacement(mask)
    witness = color(graph, edges)
    if witness is None:
        unverified.append(mask)
    else:
        counts[mask.bit_count()] += 1
        labeled_sat += size
    print(mask, mask.bit_count(), size,
          witness if witness is not None else "UNSAT claim; proof needed", flush=True)
print("Verified SAT representatives by replacement count:", sorted(counts.items()))
print("Verified SAT labeled masks:", labeled_sat, "/ 1023")
print("Masks needing an UNSAT proof:", unverified)
```
