```python
from collections import Counter
from itertools import combinations, permutations, product
import networkx as nx

def edge(u, v):
    return min(u, v), max(u, v)

def line_distances(edges):
    L = nx.line_graph(nx.Graph(edges))
    d = {edge(*e): {edge(*f): n for f, n in row.items()}
         for e, row in nx.all_pairs_shortest_path_length(L)}
    return [[d[edge(*e)][edge(*f)] for f in edges] for e in edges]

def block(v):
    return [(5*v+c, 5*v+2+p) for c in range(2) for p in range(3)]

choices = list(permutations(range(3), 2))
residual = {b: [3*c+p for c in range(2) for p in range(3) if p != b[c]]
            for b in choices}

# Exhaust all join-port choices and both blocks' ordinary-B prescriptions.
local = Counter()
for p, q in product(range(3), repeat=2):
    D = line_distances(block(0) + block(1) + [(2+p, 7+q)])
    for a, b in product(choices, repeat=2):
        X, Y = residual[a], residual[b]
        assert all(D[x][y] <= 2 for x, y in combinations(X, 2))
        assert all(D[6+x][6+y] <= 2 for x, y in combinations(Y, 2))
        cross = {(i, j) for i, x in enumerate(X) for j, y in enumerate(Y)
                 if D[x][6+y] <= 2}
        assert cross == {(i, j) for i, x in enumerate(X) for j, y in enumerate(Y)
                         if x % 3 == p and y % 3 == q}
        extensions = sum(all(i != perm[j] for i, j in cross)
                         for perm in permutations(range(4)))
        local[len(cross), extensions] += 1
print("local (cross-conflict pairs, extensions fixing first block):", sorted(local.items()))

def test(name, S, exhaustive=False):
    r = len(S)
    joins = sorted(edge(u, v) for u, v in S.edges())
    m = len(joins)
    neighbors = [sorted(S[v]) for v in range(r)]
    assert all(len(n) == 3 for n in neighbors) and nx.is_connected(S)
    J = [[joins.index(edge(v, w)) for w in n] for v, n in enumerate(neighbors)]
    E = [(5*u+2+neighbors[u].index(v), 5*v+2+neighbors[v].index(u))
         for u, v in joins] + [e for v in range(r) for e in block(v)]
    D = line_distances(E)
    assert len(set(map(lambda e: edge(*e), E))) == len(E) == 15*r//2
    assert all(d == 3 for _, d in nx.Graph(E).degree())
    cases = product(choices, repeat=r) if exhaustive else [((0, 1),)*r]
    count = 0
    for B in cases:
        colors = [0]*m + [-1]*(6*r)
        rows = [[] for _ in range(r)]
        deg = [0]*m
        for v in range(r):
            for c, p in product(range(2), range(3)):
                e = m + 6*v + 3*c + p
                if B[v][c] == p:
                    colors[e] = 1
                else:
                    j = J[v][p]
                    rows[v].append((j, e))
                    deg[j] += 1
        assert max(deg) <= 4 and all(len(row) == 4 for row in rows)
        # Pad to a 4-regular bipartite multigraph; remove four perfect matchings.
        slack = [j for j, d in enumerate(deg) for _ in range(4-d)]
        rows.extend([(j, None) for j in slack[k:k+4]] for k in range(0, len(slack), 4))
        assert len(rows) == m and all(len(row) == 4 for row in rows)
        for color in range(2, 6):
            owner = [-1]*m
            def augment(i, seen):
                for j, _ in rows[i]:
                    if j not in seen:
                        seen.add(j)
                        if owner[j] < 0 or augment(owner[j], seen):
                            owner[j] = i
                            return True
                return False
            for i in range(m):
                assert augment(i, set())
            for j, i in enumerate(owner):
                k = next(k for k, item in enumerate(rows[i]) if item[0] == j)
                _, e = rows[i].pop(k)
                if e is not None:
                    colors[e] = color
        sizes = tuple(colors.count(c) for c in range(6))
        assert sizes == (m, 2*r, r, r, r, r)
        minima = tuple(min(D[i][j] for i, j in combinations(
            [k for k, x in enumerate(colors) if x == c], 2)) for c in range(6))
        assert all(d >= (2 if c < 2 else 3) for c, d in enumerate(minima))
        count += 1
    print(name, "r =", r, "prescriptions verified =", count, "sizes =", sizes)
    if not exhaustive:
        print("  minima =", minima, "join degrees =", sorted(Counter(deg).items()))
        print("  all joins 0; internal words by block:",
              " ".join("".join(map(str, colors[m+6*v:m+6*v+6])) for v in range(r)))

test("K4", nx.complete_graph(4), exhaustive=True)
P = nx.Graph()
for i in range(5):
    P.add_edges_from([(i, (i+1)%5), (i, 5+i), (5+i, 5+(i+2)%5)])
test("Petersen", P)
H = nx.Graph()
for k in (0, 5, 10):
    H.add_edges_from((k+i, k+j) for i, j in combinations(range(4), 2) if (i,j) != (0,1))
    H.add_edges_from([(k, k+4), (k+1, k+4), (k+4, 15)])
test("three subdivided K4 lobes at a hub", H)
```
