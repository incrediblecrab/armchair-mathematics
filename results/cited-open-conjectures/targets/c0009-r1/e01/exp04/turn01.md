```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
import numpy as np

def red(a, b):
    d = abs(int(a) - int(b))
    return min(d, 14 - d) <= 4

# Rotate the first label to 0; reflect so the second lies in {1,...,6}.
orders = np.array([
    (0, p[0], *(v + s for v, s in zip(p[1:], signs)))
    for p in permutations(range(1, 7))
    for signs in product((0, 7), repeat=5)
], dtype=np.int8)
assert len(orders) == 23040
residues = orders % 7

G = nx.Graph()
G.add_nodes_from(range(14))
G.add_edges_from((a, b) for a, b in combinations(range(14), 2) if red(a, b))
cliques = list(nx.find_cliques(G))
assert not any(all(not red(a, b) for a, b in combinations(t, 2))
               for t in combinations(range(14), 3))

def maxima(hosts):
    # At the start of span d, L[i] and R[j] are the longest paths
    # starting at their minimum i or maximum j, using spans < d.
    z = hosts.T.copy()
    L = np.ones_like(z)
    R = np.ones_like(z)
    for d in range(1, len(z)):
        delta = np.abs(z[:-d] - z[d:])
        edge = (delta <= 4) | (delta >= 10)
        left, right = L[:-d], R[d:]
        # Prepending i to a right-starting path at j (or vice versa)
        # puts every remaining vertex strictly between i and j.
        new_left = np.where(edge, right + 1, 1)
        new_right = np.where(edge, left + 1, 1)
        np.maximum(left, new_left, out=left)
        np.maximum(right, new_right, out=right)
    direct, reflected = L.max(axis=0), R.max(axis=0)
    assert np.array_equal(direct, reflected)
    return direct

clique_hist = Counter()
path_hist = np.zeros(21, dtype=np.int64)
best = 21
witness = None
for cuts in combinations(range(1, 10), 6):
    # Index weights by antipodal pair rather than by run: for each
    # fixed order this is a bijection on all 84 weight assignments.
    w = np.diff((0, *cuts, 10))
    omega = max(sum(int(w[v % 7]) for v in c) for c in cliques)
    clique_hist[omega] += len(orders)
    if omega >= 9:
        continue
    half = np.repeat(orders.ravel(), w[residues].ravel()).reshape(-1, 10)
    hosts = np.concatenate((half, (half[:, ::-1] + 7) % 14), axis=1)
    lengths = maxima(hosts)
    path_hist += np.bincount(lengths, minlength=21)
    k = int(lengths.argmin())
    if int(lengths[k]) < best:
        best = int(lengths[k])
        witness = (orders[k].tolist(), w[residues[k]].tolist(), hosts[k].tolist())

total = sum(clique_hist.values())
skipped = sum(n for k, n in clique_hist.items() if k >= 9)
assert total == 1935360 and int(path_hist.sum()) + skipped == total
print("Settings:", total, "weighted clique histogram:", dict(sorted(clique_hist.items())))
print("Clique rejections:", skipped, "direct maximum histogram after filter:",
      {k: int(n) for k, n in enumerate(path_hist) if n})
print("Settings avoiding both targets:", int(path_hist[:9].sum()))

if witness is not None:
    x, weights, host = witness
    print("Minimum after filter:", best, "representatives:", x,
          "run weights:", weights, "expanded host:", host)

    # Independent certificate directly over increasing injections.
    def path_counts(k):
        rank = [i // 2 if i % 2 == 0 else k - 1 - i // 2 for i in range(k)]
        edges = list(zip(rank, rank[1:]))
        counts = [0, 0]
        for s in combinations(range(20), k):
            for orientation, t in enumerate((s, s[::-1])):
                counts[orientation] += all(red(host[t[a]], host[t[b]]) for a, b in edges)
        return counts

    triangles = sum(all(not red(host[a], host[b]) for a, b in combinations(t, 2))
                    for t in combinations(range(20), 3))
    checks = {k: path_counts(k) for k in sorted({9, best, best + 1}) if k <= 20}
    assert triangles == 0 and min(checks[best]) > 0
    assert best == 20 or checks[best + 1] == [0, 0]
    assert (checks[9] == [0, 0]) == (best < 9)
    print("Witness blue triangles:", triangles,
          "red embedding counts [direct, reflected] by order:", checks)
```
