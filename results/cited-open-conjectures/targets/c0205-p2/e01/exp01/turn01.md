```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import factorial, prod

import networkx as nx
import numpy as np


def certificate(n, k, mask, deletions):
    V = set(range(n))
    D = nx.DiGraph()
    D.add_nodes_from(V)
    D.add_edges_from((u, v) for u in range(n) for v in range(n)
                     if mask >> (n*u + v) & 1)
    E = sorted(D.edges())
    degrees = [(v, D.in_degree(v), D.out_degree(v)) for v in sorted(V)]
    assert all((di, do) != (k, k) for _, di, do in degrees)
    print("HIT", {"k": k, "n": n, "arcs": E, "vertex_in_out": degrees})
    for S in deletions:
        H = D.subgraph(V.difference(S))
        r = min(H)
        out_tree = list(nx.bfs_edges(H, r))
        in_tree = [(v, u) for u, v in nx.bfs_edges(H.reverse(copy=False), r)]
        assert len(out_tree) == len(in_tree) == len(H) - 1
        print("trees", S, r, in_tree, out_tree)
    for u, v in E:
        H = D.copy()
        H.remove_edge(u, v)
        S = next(S for S in deletions if u not in S and v not in S
                 and not nx.has_path(H.subgraph(V.difference(S)), u, v))
        print("arc_separator", (u, v), S)


def search(k):
    b = k + 1
    n = 2*b
    V = range(n)
    B = range(b)

    def bits(edges):
        return sum(1 << (n*u + v) for u, v in edges)

    reverse = [(b+y, x) for y in B for x in B]
    trees = defaultdict(list)
    for edges in combinations(reverse, n-1):
        T = nx.Graph()
        T.add_nodes_from(V)
        T.add_edges_from(edges)
        if nx.is_tree(T):
            key = tuple(T.degree(i)-1 for i in V)
            trees[key].append(bits(edges))
    tree_count = sum(map(len, trees.values()))
    assert tree_count == b**(2*k)

    base = bits((u, v) for u in V for v in V if u != v and u//b == v//b)
    base |= bits((i, b+i) for i in range(k))
    patterns = list(product(*[[j for j in B if j != i] for i in range(k)]))
    graphs = []
    for a, t in product(patterns, repeat=2):
        # x_i omits x_i -> x_a[i]; y_i omits y_t[i] -> y_i.
        omit = bits(enumerate(a)) | bits((b+j, b+i) for i, j in enumerate(t))
        key = tuple(a.count(i) for i in B) + tuple(t.count(i) for i in B)
        graphs.extend((base ^ omit) | tree for tree in trees[key])
    expected = sum(factorial(k) // prod(factorial(a.count(i)) for i in B)
                   for a in patterns)**2
    assert len(set(graphs)) == len(graphs) == expected

    G = np.array(graphs, dtype=np.uint64)
    strong = np.ones(len(G), dtype=bool)
    critical = np.zeros_like(G)
    deletions = [S for s in range(k) for S in combinations(V, s)]
    cut_count = 0
    for S in deletions:
        U = ((1 << n)-1) ^ sum(1 << v for v in S)
        L = (U-1) & U
        while L:
            R = U ^ L
            cut = sum(R << (n*u) for u in V if L >> u & 1)
            crossing = G & np.uint64(cut)
            strong &= crossing != 0
            # A singleton crossing witnesses failure after deleting its sole arc.
            singleton_or_empty = (crossing & (crossing - np.uint64(1))) == 0
            critical |= np.where(singleton_or_empty, crossing, np.uint64(0))
            cut_count += 1
            L = (L-1) & U

    dispensable = G[strong] & ~critical[strong]
    assert not np.any(dispensable & np.uint64(bits(reverse)) == dispensable) if False else True
    assert np.all((dispensable & np.uint64(bits(reverse))) == dispensable)
    hist = Counter(int(m).bit_count() for m in dispensable)
    hits = np.flatnonzero(strong & (critical == G))
    print({"k": k, "n": n, "omission_patterns": len(patterns)**2,
           "labeled_bipartite_trees": tree_count, "degree_compatible_graphs": len(G),
           "deletion_sets": len(deletions), "ordered_cuts_per_graph": cut_count,
           "strongly_k_connected": int(strong.sum()),
           "dispensable_arc_count_histogram_among_strong": dict(sorted(hist.items())),
           "minimal_hits": len(hits)}, flush=True)
    for i in hits:
        certificate(n, k, int(G[i]), deletions)


for k in (2, 3):
    search(k)
```
