```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc

print("Local generators:", {x: which(x) for x in
      ("snarkhunter", "minibaum", "genreg", "geng", "nauty-geng", "gengL",
       "shortg", "nauty-shortg", "dreadnaut", "sage", "gcc", "g++")})
print("Graph packages:", {x: bool(find_spec(x)) for x in
      ("pynauty", "igraph", "sage", "rustworkx", "numba")})
print("Local census/generator files:", sorted(
    str(p) for p in Path.cwd().glob("*")
    if p.suffix.lower() in {".g6", ".s6", ".gz", ".xz", ".bz2", ".c", ".so", ".gml"}
    or any(t in p.name.lower() for t in ("cubic", "snark", "nauty", "kernel", "census", "arm"))
)[:100])

# A remaining-type kernel: two-edge join of Petersen and the hexagonal prism.
P = nx.petersen_graph()
Q = nx.circular_ladder_graph(6)
G = nx.disjoint_union(P, Q)
G.remove_edges_from([(0, 5), (10, 16)])
G.add_edges_from([(0, 10), (5, 16)])
assert len(G) == 22 and nx.is_connected(G) and not list(nx.bridges(G))
assert all(d == 3 for _, d in G.degree()) and G.number_of_edges() == 33

edges = sorted(tuple(sorted(e)) for e in G.edges())
incident = {v: [i for i, e in enumerate(edges) if v in e] for v in G}
with Solver(name="g3") as sat:
    for i in range(len(edges)):
        sat.add_clause([3*i+c for c in (1, 2, 3)])
        for c, d in combinations((1, 2, 3), 2):
            sat.add_clause([-(3*i+c), -(3*i+d)])
    for inc in incident.values():
        for i, j in combinations(inc, 2):
            for c in (1, 2, 3):
                sat.add_clause([-(3*i+c), -(3*j+c)])
    assert not sat.solve(), "kernel unexpectedly 3-edge-colorable"

autos = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
unseen = set(edges)
counts = Counter()
first = None
while unseen:
    e = min(unseen)
    orb = {tuple(sorted((a[e[0]], a[e[1]]))) for a in autos}
    assert orb <= unseen
    unseen -= orb
    H = G.copy()
    H.remove_edge(*e)
    H.add_edges_from([(e[0], 22), (e[1], 22), (22, 23)])
    # Vertex 23 is the external black parent, excluded from the cardinality.
    clauses = [[24]]
    for v in range(23):
        for x, y in combinations(H[v], 2):
            t = [x+1, v+1, y+1]
            clauses.extend([t, [-z for z in t]])
    clauses.extend(CardEnc.equals(list(range(1, 24)), bound=11, top_id=24).clauses)
    masks = []
    with Solver(name="g3", bootstrap_with=clauses) as sat:
        for port in (-23, 23):
            if not sat.solve(assumptions=[port]):
                masks.append(None)
                continue
            B = {z-1 for z in sat.get_model() if 1 <= z <= 24}
            assert 23 in B and len(B-{23}) == 11 and (22 in B) == (port > 0)
            assert all(sum((u in B) == (v in B) for u in H[v]) <= 1 for v in range(23))
            masks.append(hex(sum(1 << v for v in B-{23})))
    state = tuple(m is not None for m in masks)
    counts[state] += 1
    if first is None:
        first = (e, len(orb), masks)
print("Petersen/prism 2-cut kernel: automorphisms", len(autos),
      "edge orbit counts by (O(-1), S(-1))", dict(counts))
print("First orbit: edge, multiplicity, verified black masks (bit 22 is port):", first)
```
