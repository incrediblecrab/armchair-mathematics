```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
import numpy as np

def mul(a, b):
    return ((a % 5 + (1 if a < 5 else -1) * (b % 5)) % 5
            + 5 * ((a // 5) ^ (b // 5)))

# Independent forest obstruction: count expanded edges and detect actual
# 4-cycles, over all 84 triples without using automorphism multiplicities.
W = np.array(list(product((1, 2, 3), repeat=10)), dtype=np.int16).T.copy()
audit = {k: Counter() for k in (4, 5)}
for T in combinations(range(1, 10), 3):
    out = [{mul(i, t) for t in T} for i in range(10)]
    inc = [{i for i in range(10) if j in out[i]} for j in range(10)]
    dout = np.stack([sum(W[j] for j in J) for J in out])
    din = np.stack([sum(W[j] for j in J) for J in inc])
    for k in (4, 5):
        R, C = dout > k, din > k
        ok = ((dout >= k) & (din >= k) & (R | C)).all(axis=0)
        heads = W * C
        degH = np.stack([sum(heads[j] for j in J) for J in out])
        h = (W * R * degH).sum(axis=0)
        v = (W * R).sum(axis=0) + heads.sum(axis=0)
        square = ((W >= 2) & R & (degH >= 2)).any(axis=0)
        for a, b in combinations(range(10), 2):
            J = out[a] & out[b]
            if J:
                square |= R[a] & R[b] & (sum(heads[j] for j in J) >= 2)
        audit[k].update(degree=int(ok.sum()),
                        passes_edge_bound=int((ok & ((h == 0) | (h < v))).sum()),
                        no_four_cycle=int((ok & ~square).sum()))
for k in (4, 5):
    print("All 84 triples, k =", k, dict(audit[k]))

# Check the two reported minimizers directly on individual vertices.
# Label class i consecutively, starting with vertex 0 in class 0.
for k, weights in [(4, [1,1,2,1,3,1,1,3,1,2]),
                   (5, [1,2,2,3,2,1,2,3,2,2])]:
    T = (1, 2, 5)
    n = sum(weights)
    classes = [range(sum(weights[:i]), sum(weights[:i+1])) for i in range(10)]
    pairs = [(a, mul(a,t)) for a in range(10) for t in T]
    G = nx.DiGraph()
    G.add_nodes_from(range(n))
    for a, b in pairs:
        G.add_edges_from(product(classes[a], classes[b]))
    V = set(G)
    tested = 0
    for size in range(k):
        for S in combinations(range(n), size):
            assert nx.is_strongly_connected(G.subgraph(V.difference(S)))
            tested += 1
    degrees = Counter((G.out_degree(u), G.in_degree(u)) for u in G)
    assert (k, k) not in degrees
    cuts = {}
    removable_arcs = 0
    sample = None
    for a, b in pairs:
        u, v = classes[a][0], classes[b][0]
        if G.out_degree(u) == k or G.in_degree(v) == k:
            continue
        H = G.copy()
        H.remove_edge(u, v)
        S = set(nx.minimum_node_cut(H, u, v))
        paths = list(nx.node_disjoint_paths(H, u, v))
        assert not {u, v} & S and not nx.has_path(H.subgraph(V - S), u, v)
        assert all(p[0] == u and p[-1] == v and nx.is_simple_path(H, p) for p in paths)
        internal = [z for p in paths for z in p[1:-1]]
        assert len(set(internal)) == len(internal) and len(paths) == len(S)
        cuts[a, b] = len(S)
        if len(S) >= k:
            removable_arcs += weights[a] * weights[b]
        if sample is None:
            sample = dict(arc=(u,v), cut=sorted(S), disjoint_bypasses=paths)
    print("k =", k, "n =", n, "arcs =", G.number_of_edges(),
          "individual deletion sets passing =", tested,
          "(out,in) multiplicities =", sorted(degrees.items()))
    print("heavy class pairs with exact endpoint cut sizes =", cuts)
    print("removable individual arcs =", removable_arcs, "sample certificate =", sample)
```
