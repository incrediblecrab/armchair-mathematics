```python
import itertools as it
import networkx as nx
from collections import Counter, deque

def alpha(G):
    return max(map(len, nx.find_cliques(nx.complement(G))), default=0)

def g6(G):
    return nx.to_graph6_bytes(G, header=False).strip().decode()

T = nx.cycle_graph(8)
T.add_edges_from([(0, 4), (3, 7)])
assert alpha(T) == 3
D = nx.disjoint_union(T, T)
seed = nx.from_graph6_bytes(b"OqMB?KO?G@?A?B?@?AO?B")
seen = []
todo = deque()

def admit(G):
    if not nx.is_connected(G) or not nx.check_planarity(G)[0] or alpha(G) != 6:
        return
    if any(H.number_of_edges() == G.number_of_edges() and nx.is_isomorphic(G, H)
           for H in seen):
        return
    seen.append(G)
    todo.append(G)

admit(seed)
for i, j in it.product(range(8), range(8, 16)):
    if D.degree(i) < 3 and D.degree(j) < 3:
        G = D.copy()
        G.add_edge(i, j)
        admit(G)

while todo:
    G = todo.popleft()
    for i, j in it.combinations([v for v in G if G.degree(v) < 3], 2):
        if not G.has_edge(i, j) and not (set(G[i]) & set(G[j])):
            H = G.copy()
            H.add_edge(i, j)
            admit(H)
    for i, j in G.edges:
        H = G.copy()
        H.remove_edge(i, j)
        admit(H)

seen.sort(key=lambda G: (G.number_of_edges(), g6(G)))
print("core census by edge count:", sorted(Counter(G.number_of_edges() for G in seen).items()))
for G in seen:
    assert len(G) == 16 and max(dict(G.degree()).values()) <= 3 and not any(nx.triangles(G).values())
    cubic = {v for v in G if G.degree(v) == 3}
    paths = [(a, b, c) for b in sorted(cubic)
             for a, c in it.combinations(sorted(set(G[b]) & cubic), 2)
             if len((set(G[a]) | set(G[b]) | set(G[c])) - {a, b, c}) == 5]
    print(repr(g6(G)), "edges", G.number_of_edges(), "alpha", alpha(G),
          "cubic vertices", len(cubic), "eligible paths", len(paths))
```
