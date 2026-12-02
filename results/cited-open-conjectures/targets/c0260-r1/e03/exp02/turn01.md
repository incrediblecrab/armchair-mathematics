```python
from pathlib import Path
from importlib.util import find_spec
from importlib.metadata import distributions
from itertools import product
import shutil
import networkx as nx

print("NetworkX", nx.__version__)
print("named constructors:", [n for n in dir(nx) if any(s in n.lower() for s in ("watkins", "blanusa", "snark"))])
print("optional graph libraries:", {n: bool(find_spec(n)) for n in
      ("sage", "igraph", "pynauty", "graph_tool", "graphtheory", "graphillion")})
print("offline tools:", {n: shutil.which(n) for n in ("sage", "gap", "WolframKernel", "labelg", "nauty-labelg")})
print("local graph data:", [str(p) for p in Path.cwd().glob("*")
      if p.suffix.lower() in (".g6", ".s6", ".graph6", ".graphml") or
      any(s in p.name.lower() for s in ("watkins", "blanusa", "snark", "graph"))])
hits = []
for dist in distributions():
    for p in dist.files or ():
        if any(s in str(p).lower() for s in ("watkins", "blanusa", "szekeres", "snark", "smallgraphs.py")):
            hits.append((dist.metadata["Name"], str(p)))
print("named installed resources:", hits[:100])

# Construct the two Blanusa graphs as Petersen dot products and distinguish
# the isomorphism types before selecting the first snark.
P = nx.petersen_graph()
edge = lambda u, v: tuple(sorted((u, v)))
edges = sorted(edge(u, v) for u, v in P.edges())
u, v = e = edges[0]
ports = sorted(set(P[u]) - {v}) + sorted(set(P[v]) - {u})
L = nx.Graph()
L.add_nodes_from(edges)
L.add_edges_from((a, b) for i, a in enumerate(edges) for b in edges[i+1:] if set(a) & set(b))
types = []
for f in edges:
    if set(e) & set(f):
        continue
    for flip in product((False, True), repeat=2):
        Q = nx.relabel_nodes(P, lambda i: i+10)
        Q.remove_edges_from([(a+10,b+10) for a,b in (e,f)])
        H = nx.compose(P.subgraph(set(P)-{u,v}), Q)
        out = list(e[::-1] if flip[0] else e) + list(f[::-1] if flip[1] else f)
        H.add_edges_from((a,b+10) for a,b in zip(ports,out))
        if not any(nx.is_isomorphic(H,T) for T in types):
            types.append(H)
            aut = sum(1 for _ in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter())
            ordered = nx.convert_node_labels_to_integers(H, ordering="sorted")
            print("Blanusa type:", "e,f", e,f, "flips", flip, "distance", nx.shortest_path_length(L,e,f),
                  "automorphisms", aut, "diameter", nx.diameter(H),
                  "g6", nx.to_graph6_bytes(ordered, header=False).decode().strip())
```

