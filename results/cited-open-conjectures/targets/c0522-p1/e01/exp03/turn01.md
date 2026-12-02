```python
from itertools import combinations, product
from math import prod
from collections import Counter
import networkx as nx
import numpy as np

cap = np.array([2, 3, 4, 4, 5, 6], dtype=np.int64)
classes = range(6)
pairs = list(combinations(classes, 2))
types = pairs + [(i, i) for i in classes]
flags = list(product((0, 1), repeat=6))  # 1 = clique in H
occ = np.array(list(product(*(range(int(c) + 1) for c in cap))), dtype=np.int64)
stride = np.array([prod(int(c) + 1 for c in cap[i+1:]) for i in classes])
total = occ.sum(axis=1)
N = len(occ)
half = np.flatnonzero(total == 12)
assert N == 12600 and np.array_equal(occ[N-1-half], cap-occ[half])

# Fix one labeled vertex in the first occupied class. Each available
# partner in class j contributes the count for the same predecessor.
layers = []
for t in range(2, 25, 2):
    rows = np.flatnonzero(total == t)
    first = np.argmax(occ[rows] > 0, axis=1)
    mult = occ[rows].copy()
    mult[np.arange(len(rows)), first] -= 1
    pred = rows[:, None] - stride[first][:, None] - stride[None, :]
    pred[mult == 0] = 0
    code = 6 * first[:, None] + np.arange(6)
    layers.append((rows, mult, pred, code))

# A forced labeled edge cannot have an extra twin of either endpoint
# in the half: transposing the twin and endpoint avoids that edge.
slots = {}
for i, j in types:
    eligible = ((occ[half, i] == 2) if i == j else
                ((occ[half, i] == 1) & (occ[half, j] == 1)))
    s = half[eligible]
    slots[i, j] = s, s - stride[i] - stride[j]

connected = eligible_q = 0
accepted, extendable, all_halves, minimal = (Counter() for _ in range(4))
removable_hist, critical_cross_hist = Counter(), Counter()
best_key = best = first_hit = None

for edges in combinations(pairs, 6):
    Q = nx.Graph()
    Q.add_nodes_from(classes)
    Q.add_edges_from(edges)
    if not nx.is_connected(Q):
        continue
    connected += 1
    q = np.zeros((6, 6), dtype=bool)
    for i, j in edges:
        q[i, j] = q[j, i] = True
    external = q @ cap
    if max(external) > 9:
        continue
    eligible_q += 1
    A = ~q
    for f in flags:
        degH = external + (cap - 1) * f
        delta = 23 - int(max(degH))
        if delta < 14:
            continue
        accepted[delta] += 1
        np.fill_diagonal(A, np.logical_not(f))
        flat = A.ravel()
        # Even K24 has only 23!! perfect matchings, so int64 is exact.
        p = np.zeros(N, dtype=np.int64)
        p[0] = 1
        for rows, mult, pred, code in layers:
            p[rows] = (p[pred] * mult * flat[code]).sum(axis=1)
        good = p[half] > 0
        if not p[-1] or not np.array_equal(good, p[N-1-half] > 0):
            continue
        extendable[delta] += 1
        if good.all():
            all_halves[delta] += 1

        witnesses, removable = {}, []
        for i, j in types:
            if not A[i, j]:
                continue
            s, rest = slots[i, j]
            hits = np.flatnonzero((p[N-1-s] > 0) & (p[s] > 0) &
                                  (p[s] == p[rest]))
            if not hits.size:
                removable.append((i, j))
                continue
            a = int(s[hits[0]])
            witnesses[i, j] = (occ[a].tolist(), int(p[a]),
                                int(p[rest[hits[0]]]), int(p[N-1-a]))
        removable_hist[len(removable)] += 1
        cross = sum(i != j for i, j in witnesses)
        critical_cross_hist[cross] += 1
        key = (len(removable), -cross)
        if best_key is None or key < best_key or not removable:
            record = dict(H_joins=edges, H_clique_flags=f, delta=delta,
                          full_PM=int(p[-1]), bad_half_vectors=int((~good).sum()),
                          removable=removable, witnesses=witnesses)
            if best_key is None or key < best_key:
                best_key, best = key, record
            if not removable and first_hit is None:
                first_hit = record
        if not removable:
            minimal[delta] += 1

print("connected labeled quotients:", connected, "degree-eligible quotients:", eligible_q)
print("occupancy vectors of size 12:", len(half))
for name, counts in [("degree-eligible", accepted), ("6-extendable", extendable),
                     ("all halves matchable", all_halves), ("minimal", minimal)]:
    print(name, "total:", sum(counts.values()), "by delta:", dict(sorted(counts.items())))
print("removable edge types per extendable graph:", dict(sorted(removable_hist.items())))
print("critical cross-class types per extendable graph:", dict(sorted(critical_cross_hist.items())))
print("first counterexample:", first_hit)
print("fewest removable types example:", best)
```
