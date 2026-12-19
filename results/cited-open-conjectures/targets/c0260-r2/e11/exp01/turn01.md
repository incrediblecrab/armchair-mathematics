```python
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Minisat22

# Base vertex 2*i+b belongs to layer i. Digit k puts sorted neighbors
# 0 and k+1 on split end 0, and the other two on split end 1.
V = range(10)
base = [(u, v) for u, v in combinations(V, 2)
        if (u // 2 - v // 2) % 5 in (1, 4)]
N = [sorted(v for v in V if (u // 2 - v // 2) % 5 in (1, 4)) for u in V]
A = [[frozenset((n[0], n[k + 1])) for k in range(3)] for n in N]

# The five layers are exactly the equal-neighborhood classes. Their
# quotient is C5, so all automorphisms are layer flips and cycle symmetries.
actions = []
for sign, shift, mask in product((1, -1), range(5), range(32)):
    p = tuple(2 * ((shift + sign * (u // 2)) % 5)
              + ((u % 2) ^ ((mask >> (u // 2)) & 1)) for u in V)
    action = [None] * 10
    for u, w in enumerate(p):
        remap = []
        for pair in A[u]:
            image = frozenset(p[v] for v in pair)
            if N[w][0] not in image:
                image = frozenset(N[w]) - image
            remap.append(A[w].index(image))
        action[w] = (u, tuple(remap))
    actions.append(tuple(action))
assert len(set(actions)) == 320

seen, reps = set(), []
for d in product(range(3), repeat=10):
    if d in seen:
        continue
    orbit = {tuple(m[d[u]] for u, m in action) for action in actions}
    assert d == min(orbit) and seen.isdisjoint(orbit) and 320 % len(orbit) == 0
    seen.update(orbit)
    reps.append((d, len(orbit)))
assert len(seen) == sum(w for _, w in reps) == 3**10
print("orbits:", len(reps), "size histogram:", sorted(Counter(w for _, w in reps).items()),
      flush=True)

def var(i, c):
    return 6 * i + c + 1

colors = range(6)
edge_pairs = list(combinations(range(30), 2))
density = Counter()
best = None
for d, weight in reps:
    def end(u, v):
        return 2 * u + int(v not in A[u][d[u]])

    E = ([(2*u, 2*u+1) for u in V]
         + [(end(u, v), end(v, u)) for u, v in base])
    G = nx.Graph(E)
    assert len(G) == 20 and G.number_of_edges() == 30
    assert all(deg == 3 for _, deg in G.degree()) and nx.is_connected(G)

    L = nx.Graph()
    L.add_nodes_from(range(30))
    L.add_edges_from((i, j) for i, j in edge_pairs if not set(E[i]).isdisjoint(E[j]))
    D = dict(nx.all_pairs_shortest_path_length(L))
    cnf = []
    for i in range(30):
        cnf.append([var(i, c) for c in colors])
        cnf.extend([-var(i, a), -var(i, b)] for a, b in combinations(colors, 2))
    for i, j in edge_pairs:
        r = D[i][j]
        if r <= 2:
            for c in (colors if r == 1 else range(2, 6)):
                cnf.append([-var(i, c), -var(j, c)])

    with Minisat22(bootstrap_with=cnf) as solver:
        if not solver.solve():
            print("UNSAT candidate, proof still required:", d, E, flush=True)
            raise SystemExit
        pos = {v for v in solver.get_model() if v > 0}
    chosen = [[c for c in colors if var(i, c) in pos] for i in range(30)]
    assert all(len(row) == 1 for row in chosen)
    word = [row[0] for row in chosen]

    # Verify the witness directly in G, independently of L and the SAT clauses.
    minima = []
    for c in colors:
        I = [i for i in range(30) if word[i] == c]
        endpoints = {v for i in I for v in E[i]}
        assert len(endpoints) == 2 * len(I)
        if c >= 2:
            assert sum(u in endpoints and v in endpoints for u, v in E) == len(I)
        minima.append(min((D[i][j] for i, j in combinations(I, 2)), default="inf"))

    close = sum(D[i][j] <= 2 for i, j in edge_pairs)
    density[close] += weight
    if best is None or close > best[0]:
        best = (close, ''.join(map(str, d)), ''.join(map(str, word)), minima)

print("checked SAT orbits:", len(reps), "covered labeled splits:", sum(density.values()))
print("pairs at distance <=2 : labeled splits", sorted(density.items()))
print("densest witness (close pairs, split digits, color word, class minimum distances):", best)
print("Word order: ten split edges by base vertex, then old edges by lexicographic base pair.")
```
