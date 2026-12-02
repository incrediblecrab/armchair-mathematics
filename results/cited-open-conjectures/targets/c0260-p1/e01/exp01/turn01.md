```python
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations

import networkx as nx
from pysat.solvers import Glucose3

# Colors 0,1 are ordinary; 2,3,4,5 are strong.
def edge(u, v):
    return (u, v) if u < v else (v, u)

prism = nx.Graph([(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
                  (0, 3), (1, 4), (2, 5)])
specs = [
    ("K4", nx.complete_graph(4), 0, 1),
    ("K33", nx.complete_bipartite_graph(3, 3), 0, 3),
    ("prism-rim", prism, 0, 1),
    ("prism-rung", prism, 0, 3),
    ("Petersen", nx.petersen_graph(), 0, 1),
]
records = list(permutations(range(6), 3))  # (bridge, xu, xv), all incident at x
lobes, witnesses, masks = {}, {}, {}

def verify(G, coloring):
    assert set(coloring) == {edge(u, v) for u, v in G.edges()}
    assert all(c in range(6) for c in coloring.values())
    L = nx.line_graph(G)
    for e in L:
        c = coloring[edge(*e)]
        for f, d in nx.single_source_shortest_path_length(L, e, cutoff=2).items():
            if 0 < d <= (1 if c < 2 else 2):
                assert c != coloring[edge(*f)], (e, f, d, c)

for name, base, u, v in specs:
    G = base.copy()
    x, h = len(base), len(base) + 1
    G.remove_edge(u, v)
    G.add_edges_from([(u, x), (v, x), (x, h)])
    E = sorted(edge(a, b) for a, b in G.edges())
    ports = [E.index(edge(a, x)) for a in (h, u, v)]
    lobes[name] = (E, h, ports)
    W = witnesses[name] = {}

    def lit(i, c):
        return 6 * i + c + 1

    with Glucose3() as sat:
        for i in range(len(E)):
            sat.add_clause([lit(i, c) for c in range(6)])
            for c, k in combinations(range(6), 2):
                sat.add_clause([-lit(i, c), -lit(i, k)])
        for i, j in combinations(range(len(E)), 2):
            touch = not set(E[i]).isdisjoint(E[j])
            linked = any(G.has_edge(a, b) for a in E[i] for b in E[j])
            if touch or linked:
                for c in range(0 if touch else 2, 6):
                    sat.add_clause([-lit(i, c), -lit(j, c)])
        for k, r in enumerate(records):
            if sat.solve(assumptions=[lit(i, c) for i, c in zip(ports, r)]):
                model = set(sat.get_model())
                colors = tuple(next(c for c in range(6) if lit(i, c) in model)
                               for i in range(len(E)))
                assert tuple(colors[i] for i in ports) == r
                verify(G, dict(zip(E, colors)))
                W[k] = colors

    masks[name] = sum(1 << k for k in W)
    kinds = Counter("".join("O" if c < 2 else "S" for c in records[k]) for k in W)
    print(name, "feasible ordered records:", len(W), "by port kinds:", dict(sorted(kinds.items())))

def compatible(r, s):
    b, p, q = r
    a, t, u = s
    return b != a and (b < 2 or b not in (t, u)) and (a < 2 or a not in (p, q))

neighbors = [sum(1 << j for j, s in enumerate(records) if compatible(r, s))
             for r in records]

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def check_gluing(names, color_vectors):
    G, coloring = nx.Graph(), {}
    for pos, (name, colors) in enumerate(zip(names, color_vectors)):
        E, h, _ = lobes[name]
        def vertex(a):
            return -1 if a == h else 20 * pos + a
        for (u, v), c in zip(E, colors):
            e = edge(vertex(u), vertex(v))
            assert e not in coloring
            G.add_edge(*e)
            coloring[e] = c
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    verify(G, coloring)

# Also look for a compact certificate: one local coloring per type usable
# in all three roles. With ports (2,1,3), the bridge can be changed to 0;
# swapping ordinary colors then gives the role with bridge 1.
template = records.index((2, 1, 3))
uniform = all(template in W for W in witnesses.values())
if uniform:
    print("Template colors in lexicographic undirected edge order; x=n, h=n+1:")
    for name in lobes:
        print(name, "".join(map(str, witnesses[name][template])))

counts = {}
for names in combinations_with_replacement(lobes, 3):
    A, B, C = names
    count, first = 0, None
    for i in bits(masks[A]):
        for j in bits(neighbors[i] & masks[B]):
            choices = neighbors[i] & neighbors[j] & masks[C]
            count += choices.bit_count()
            if choices and first is None:
                first = (i, j, next(bits(choices)))
    counts[names] = count
    if first is None:
        print("EMPTY:", names)
        continue
    check_gluing(names, [witnesses[t][k] for t, k in zip(names, first)])
    if uniform:
        vectors = []
        for pos, name in enumerate(names):
            colors = list(witnesses[name][template])
            if pos == 1:
                colors = [1-c if c < 2 else c for c in colors]
            colors[lobes[name][2][0]] = pos
            vectors.append(colors)
        check_gluing(names, vectors)

assert len(counts) == 35
print("Triples with a globally verified coloring:", sum(n > 0 for n in counts.values()), "/ 35")
print("Compatible record counts (fixed lobe positions and named colors) -> number of triples:",
      dict(sorted(Counter(counts.values()).items())))
print("Minimum:", min(counts.values()), "attained by",
      [t for t, n in counts.items() if n == min(counts.values())])
print("Single-template-per-type certificate verified for all 35:", uniform)
```
