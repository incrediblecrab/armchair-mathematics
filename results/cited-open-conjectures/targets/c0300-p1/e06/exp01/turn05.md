```python
from itertools import combinations
import networkx as nx

# A port with no exterior edge can be free, or its degree slot can be
# consumed by an extra edge inside the two pentagons. Keep the two
# pentagon vertices opposite the shared edge, 2 and 6, of degree two.
base = [(i, (i+1) % 8) for i in range(8)] + [(0, 4)]
ports = (1, 3, 5, 7)
triples = [s for s in range(256) if s.bit_count() == 3]

def patch_coloring(edges, forbidden):
    adj = [set() for _ in range(8)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    domains = [[s for s in triples if not s & forbidden.get(i, 0)]
               for i in range(8)]
    def search(assign):
        if len(assign) == 8:
            return tuple(assign[i] for i in range(8))
        choices = [(i, [s for s in domains[i] if all(
            not s & assign[j] for j in adj[i] if j in assign)])
            for i in range(8) if i not in assign]
        i, options = min(choices, key=lambda a: (len(a[1]), -len(adj[a[0]]), a[0]))
        for s in options:
            out = search({**assign, i: s})
            if out is not None:
                return out
        return None
    return search({})

pairs = list(combinations(ports, 2))
for n in (1, 2):
    for chords in combinations(pairs, n):
        used = {u for edge in chords for u in edge}
        if len(used) != 2*n:
            continue
        edges = base + list(chords)
        G = nx.Graph(edges)
        if any(nx.triangles(G).values()):
            continue
        if not nx.check_planarity(G)[0]:
            core = G.copy()
            for u in (2, 6):
                a, b = core[u]
                core.remove_node(u)
                core.add_edge(a, b)
            assert nx.is_isomorphic(core, nx.complete_bipartite_graph(3, 3))
            print("excluded by explicit K3,3 subdivision:", chords)
            continue
        free = [i for i in ports if i not in used]
        assert len(free) == 2
        a, b = free
        # The entire two-bit marginal polytope has endpoints 8*p11=0,3.
        # Uniform colors 0..7 realize both; coupling preserves the exterior.
        for ext_b, overlap in [(56, 0), (7, 3)]:
            ext = {a: 7, b: ext_b}
            assert (7 & ext_b).bit_count() == overlap
            law = patch_coloring(edges, ext)
            if law is not None:
                assert all(x.bit_count() == 3 for x in law)
                assert all(not law[i] & law[j] for i, j in edges)
                assert all(not law[i] & x for i, x in ext.items())
            print("chords", chords, "ports", free, "8*p11", overlap,
                  "exact eight-color extension", law)
```
