```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# Close the Brooks exception without relying on the earlier order-ten census.
# Splitting a K5 vertex into a matching edge partitions its four neighbors
# into two unordered pairs. Digit 0, 1, or 2 selects the partner of the
# smallest neighbor from the other three, in increasing order.
V = range(5)
def partition(left, right):
    return tuple(sorted((tuple(sorted(left)), tuple(sorted(right)))))

parts = []
for i in V:
    a, *rest = sorted(set(V) - {i})
    parts.append([partition((a, b), set(rest) - {b}) for b in rest])

def orbit(x):
    images = set()
    for p in permutations(V):
        y = [None] * 5
        for i in V:
            left, right = parts[i][x[i]]
            image = partition([p[j] for j in left], [p[j] for j in right])
            y[p[i]] = parts[p[i]].index(image)
        images.add(tuple(y))
    return images

def edge(u, v):
    return tuple(sorted((u, v)))

def lift(x):
    M = {edge(2*i, 2*i+1) for i in V}
    G = nx.Graph()
    G.add_edges_from(M)
    for i, j in combinations(V, 2):
        G.add_edge(2*i + int(j not in parts[i][x[i]][0]),
                   2*j + int(i not in parts[j][x[j]][0]))
    assert len(G) == 10 and all(d == 3 for _, d in G.degree())
    return G, M

def factor_lengths(G, M):
    F = G.copy()
    F.remove_edges_from(M)
    assert all(d == 2 for _, d in F.degree())
    return tuple(sorted(map(len, nx.connected_components(F))))

def matchings(G, remaining):
    if not remaining:
        yield ()
        return
    u = min(remaining)
    for v in G[u]:
        if v in remaining:
            for tail in matchings(G, remaining - {u, v}):
                yield (edge(u, v),) + tail

def certificate(G):
    L = nx.relabel_nodes(nx.line_graph(G), lambda e: edge(*e))
    D = dict(nx.all_pairs_shortest_path_length(L))
    E = sorted(L)
    var = lambda i, c: 1 + 6*i + c
    with Solver(name="g3") as s:
        for i in range(len(E)):
            s.add_clause([var(i,c) for c in range(6)])
            for a,b in combinations(range(6), 2):
                s.add_clause([-var(i,a), -var(i,b)])
        for i,j in combinations(range(len(E)), 2):
            for c in range(6):
                if D[E[i]][E[j]] <= (1 if c < 2 else 2):
                    s.add_clause([-var(i,c), -var(j,c)])
        assert s.solve()
        colors = []
        for i in range(len(E)):
            c = next(c for c in range(6) if s.solve(assumptions=[var(i,c)]))
            s.add_clause([var(i,c)])
            colors.append(c)
    assert all(colors[i] != colors[j] or D[E[i]][E[j]] >= (2 if colors[i] < 2 else 3)
               for i,j in combinations(range(len(E)), 2))
    return ''.join(map(str, colors))

unseen = set(product(range(3), repeat=5))
summary = Counter()
print("split | orbit size | original cycle lengths | oddness | coloring in sorted edge order")
while unseen:
    x = min(unseen)
    orb = orbit(x)
    assert orb <= unseen
    unseen -= orb
    G, M = lift(x)
    lengths = factor_lengths(G, M)
    oddness = min(sum(n % 2 for n in factor_lengths(G, N))
                  for N in matchings(G, set(G)))
    summary[lengths, oddness] += len(orb)
    print(''.join(map(str, x)), len(orb), lengths, oddness, certificate(G))
assert sum(summary.values()) == 3**5
print("labelled splits by (factor lengths, oddness):", sorted(summary.items()))
```
