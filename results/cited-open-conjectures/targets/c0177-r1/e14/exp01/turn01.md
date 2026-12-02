```python
import os, shutil, importlib.util, itertools
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

tools = ("geng", "nauty-geng", "genreg", "minibaum", "snarkhunter", "shortg",
         "nauty-shortg", "labelg", "nauty-labelg", "dreadnaut", "bliss", "cc", "c++")
print("tools:", {t: shutil.which(t) for t in tools if shutil.which(t)})
print("modules:", {m: bool(importlib.util.find_spec(m)) for m in
                   ("pynauty", "igraph", "sage", "numba", "cffi", "rdkit")})
print("cwd:", os.getcwd(), "local entries:", sorted(os.listdir("."))[:60])

def colour(g):
    n = len(g)
    radius = (1, 1, 2, 3)
    clauses = []
    for u in range(n):
        vs = list(range(4*u+1, 4*u+5))
        clauses.append(vs)
        clauses.extend([-a, -b] for a, b in itertools.combinations(vs, 2))
        for v, d in nx.single_source_shortest_path_length(g, u, cutoff=3).items():
            if u < v:
                clauses.extend([-vs[i], -(4*v+i+1)] for i, r in enumerate(radius) if d <= r)
    with Solver(name="g4", bootstrap_with=clauses) as s:
        if not s.solve():
            return None, len(clauses)
        pos = set(x for x in s.get_model() if x > 0)
    w = [next(i for i in range(4) if 4*u+i+1 in pos) for u in range(n)]
    for u, v in itertools.combinations(range(n), 2):
        if w[u] == w[v]:
            assert nx.shortest_path_length(g, u, v) > radius[w[u]]
    return "".join("ABCD"[i] for i in w), len(clauses)

p = nx.petersen_graph()
print("Petersen (witness, clauses):", colour(p))
for j, e in enumerate(sorted(p.edges())):
    g = p.copy()
    g.remove_edge(*e)
    w, k = colour(g)
    assert w is not None
    if not j:
        print("Petersen minus edge:", e, nx.to_graph6_bytes(g, header=False).strip(), w, k)
print("checked all", p.number_of_edges(), "single-edge deletions")

counts = Counter()
for g in nx.graph_atlas_g():
    if not len(g) or not nx.is_connected(g) or max(dict(g.degree()).values()) > 3:
        continue
    low = [u for u in g if g.degree(u) < 3]
    if any(not g.has_edge(u, v) for u, v in itertools.combinations(low, 2)):
        continue
    assert colour(g)[0] is not None
    counts[len(g)] += 1
print("colourable edge-maximal connected atlas graphs by order:", sorted(counts.items()))
```
