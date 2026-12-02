```python
from pathlib import Path
from shutil import which
from importlib.util import find_spec
from ctypes.util import find_library
from itertools import combinations
import networkx as nx
from pysat.card import CardEnc
from pysat.solvers import Solver

print("generators/tools:", {s: which(s) for s in (
    "genreg", "minibaum", "snarkhunter", "geng", "nauty-geng",
    "dreadnaut", "nauty-labelg", "g++", "clang++")})
print("canonical-label libraries:", {s: find_library(s) for s in ("nauty", "bliss", "igraph")})
print("Python modules:", {s: bool(find_spec(s)) for s in ("pynauty", "igraph", "sage")})
print("local census inputs:", [str(p) for p in Path.cwd().iterdir()
      if p.suffix in (".g6", ".s6", ".gz") or "cubic" in p.name.lower()][:60])

# First order-20 kernel: flower snark J5. In column i the hub is 4*i;
# offsets 1,2,3 are spokes. Offset 1 closes straight; offsets 2,3 cross at the seam.
G = nx.Graph()
for i in range(5):
    for j in (1, 2, 3):
        G.add_edge(4*i, 4*i+j)
        k = 5-j if i == 4 and j != 1 else j
        G.add_edge(4*i+j, 4*((i+1) % 5)+k)
assert len(G) == 20 and nx.is_connected(G) and all(d == 3 for _, d in G.degree())

def edge(u, v):
    return tuple(sorted((u, v)))

autos = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
unseen = {edge(u, v) for u, v in G.edges()}
while unseen:
    u, v = min(unseen)
    orbit = {edge(f[u], f[v]) for f in autos}
    unseen -= orbit
    A = G.copy()
    A.remove_edge(u, v)
    A.add_edges_from([(u, 20), (v, 20), (20, 21)])  # vertex 21: external black parent
    clauses = [[22]]
    for x in range(21):
        for y, z in combinations(A[x], 2):
            t = [x+1, y+1, z+1]
            clauses.extend([t, [-a for a in t]])
    # Exactly ten black arm vertices gives arm weight -1; the parent is not counted.
    clauses += CardEnc.equals(list(range(1, 22)), bound=10, top_id=22).clauses
    states = []
    with Solver(name="g3", bootstrap_with=clauses) as s:
        for port_bit in (0, 1):
            if not s.solve(assumptions=[21 if port_bit else -21]):
                states.append(None)
                continue
            B = {a-1 for a in s.get_model() if 1 <= a <= 22}
            assert 21 in B and len(B-{21}) == 10 and (20 in B) == bool(port_bit)
            assert all(sum((y in B) == (x in B) for y in A[x]) <= 1 for x in range(21))
            states.append(hex(sum(1 << x for x in B-{21})))
    print("J5 edge, orbit size, weight -1 masks [white port, black port]:", (u,v), len(orbit), states)
```
