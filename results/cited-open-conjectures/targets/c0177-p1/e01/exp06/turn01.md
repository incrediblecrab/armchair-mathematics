```python
from itertools import combinations
import networkx as nx
import numpy as np

V = [''.join(p) for p in combinations('12345', 2)]
L, R = ('12', '13'), ('34', '24')
rad = (1, 1, 2, 3)
G = nx.Graph()
G.add_nodes_from(V)
G.add_edges_from((u, v) for u, v in combinations(V, 2) if set(u).isdisjoint(v))
assert G.number_of_edges() == 15
G.remove_edges_from(zip(L, R))
D = dict(nx.all_pairs_shortest_path_length(G))
assert all(D[u][v] >= 2 for u, v in combinations(L + R, 2))

earlier = [[tuple(j for j in range(i) if D[V[i]][V[j]] <= r) for r in rad]
           for i in range(len(V))]
word = []
representative = {}
total = 0

def profile(p):
    return tuple(min([r] + [D[p][v] for v, c in zip(V, word) if c == k])
                 for k, r in enumerate(rad))

def enumerate_block(i):
    global total
    if i == len(V):
        total += 1
        key = (tuple(map(profile, L)), tuple(map(profile, R)))
        representative.setdefault(key, ''.join(map(str, word)))
        return
    for k in range(4):
        if all(word[j] != k for j in earlier[i][k]):
            word.append(k)
            enumerate_block(i + 1)
            word.pop()

enumerate_block(0)
left = sorted({l for l, r in representative})
right = sorted({r for l, r in representative})
li = {l: i for i, l in enumerate(left)}
ri = {r: i for i, r in enumerate(right)}
H = np.zeros((len(left), len(right)), dtype=bool)
for l, r in representative:
    H[li[l], ri[r]] = True

def seam(r, l, swap):
    return all(r[i][k] + 1 + l[i ^ swap][k] > radius
               for i in range(2) for k, radius in enumerate(rad))

J = [np.array([[seam(r, l, t) for l in left] for r in right], dtype=bool)
     for t in (0, 1)]
A, B = (H @ j for j in J)  # Boolean matrix products
print("vertex order:", V, "block edges:", sorted(G.edges()))
print("block colourings:", total, "H shape:", H.shape, "H nonzeros:", int(H.sum()))
print("single port profile counts:", [len({s[i] for s in side})
                                      for side in (left, right) for i in range(2)])
print("J nonzeros (id,swap):", [int(j.sum()) for j in J])
print("n, nonzeros(A^(n-1)), nonzero diagonal entries (id,swap):")
P, e, seen = A.copy(), 1, {}
failures = []
while P.tobytes() not in seen:
    seen[P.tobytes()] = e
    Q = P @ A
    traces = (int(np.count_nonzero(Q.diagonal())),
              int(np.count_nonzero((P @ B).diagonal())))
    print(e + 1, int(P.sum()), traces)
    failures.extend((e + 1, t) for t in (0, 1) if traces[t] == 0)
    P, e = Q, e + 1
print("exact power repeat:", e, seen[P.tobytes()], "failures:", failures)

# Seek a short, directly checkable certificate for all lengths. A two-block
# identity cycle based at a can be inserted before any closing word based at a.
items = sorted(representative, key=representative.get)
ls = [li[l] for l, r in items]
rs = [ri[r] for l, r in items]
K = [j[np.ix_(rs, ls)] for j in J]

def closing_word(a, n, t):
    for b in np.flatnonzero(K[0][a]):
        if n == 2 and K[t][b, a]:
            return (a, b)
        if n == 3:
            cs = np.flatnonzero(K[0][b] & K[t][:, a])
            if len(cs):
                return (a, b, cs[0])
    return None

def verify(words, t):
    n = len(words)
    ring = nx.Graph()
    for i in range(n):
        ring.add_edges_from(((i, u), (i, v)) for u, v in G.edges())
        for p in range(2):
            ring.add_edge((i, R[p]), ((i + 1) % n, L[p ^ (t if i == n-1 else 0)]))
    assert nx.is_connected(ring) and all(d == 3 for _, d in ring.degree())
    colour = {(i, v): int(w[j]) for i, w in enumerate(words) for j, v in enumerate(V)}
    for u, ds in nx.all_pairs_shortest_path_length(ring):
        assert all(u == v or colour[u] != colour[v] or d > rad[colour[u]]
                   for v, d in ds.items())

for a in range(len(items)):
    cert = {(n, t): closing_word(a, n, t) for n in (2, 3) for t in (0, 1)}
    if all(cert.values()):
        for (n, t), path in cert.items():
            words = [representative[items[i]] for i in path]
            verify(words, t)
            print("verified block words", (n, t), words)
        break
else:
    print("no common anchor for the four short words")
```
