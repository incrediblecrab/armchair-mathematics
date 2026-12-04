```python
from itertools import combinations
import networkx as nx
import numpy as np

def core(sizes, rows):
    offsets = np.cumsum([0] + sizes)
    blue = np.zeros((sum(sizes), sum(sizes)), dtype=bool)
    blocks = [slice(s, t) for s, t in zip(offsets, offsets[1:])]
    for i, j in combinations(range(len(sizes)), 2):
        blue[blocks[i], blocks[j]] = True
    product = np.eye(sizes[0], dtype=bool)
    for i, masks in enumerate(rows):
        rel = np.array([[(m >> j) & 1 for j in range(sizes[i+1])]
                        for m in masks], dtype=bool)
        blue[blocks[i], blocks[i+1]] = rel
        product = product @ rel
    blue[blocks[0], blocks[-1]] = ~product
    return blue | blue.T

A = core([7, 5, 7], [[0,31,31,0,31,0,31], [85]*5])
B = core([5]*4, [[16,31,16,31,31], [30,30,24,26,0], [31,13,13,13,13]])
assert (A.sum()//2, B.sum()//2) == (73, 113)

# -1 = fixed red, 0 = fixed blue, 1+20*i+j = free edge A_i B_j.
M = np.zeros((39, 39), dtype=np.int16)
M[:19,:19] = np.where(A, 0, -1)
M[19:,19:] = np.where(B, 0, -1)
M[:19,19:] = np.arange(1,381).reshape(19,20)
M[19:,:19] = M[:19,19:].T
Q = np.array(list(combinations(range(39), 5)), dtype=np.int16)

def layout(h):
    order = []
    i = 0
    for j in range(20):
        if j != h:
            order.append(i)
            i += 1
        order.append(19+j)
    return np.array(order)

def conflicts(qids, perimeter):
    p = perimeter[qids]
    pairs = np.sort(p[p > 0].reshape(-1, 2), axis=1)
    pairs, first = np.unique(pairs, axis=0, return_index=True)
    return {tuple(pair): int(k) for pair, k in zip(pairs.tolist(), qids[first])}

def maximum(cert):
    g = nx.Graph()
    g.add_nodes_from(range(1,381))
    g.add_edges_from(cert)
    return sorted(tuple(sorted(e)) for e in nx.max_weight_matching(g, maxcardinality=True))

def verify(matching, cert, reference, h):
    pos = np.argsort(layout(h))
    used = set()
    for x, y in matching:
        labels = reference[Q[cert[x, y]]]
        labels = labels[np.argsort(pos[labels])]
        codes = sorted(M[u,v] for u,v in zip(labels, np.roll(labels, -1)))
        assert codes == [0, 0, 0, x, y] and 0 < x < y
        assert x not in used and y not in used
        used.update((x, y))
    assert len(used) == 2*len(matching)

sizes = []
for h in range(20):
    order = layout(h)
    local = M[np.ix_(order, order)]
    perimeter = local[Q, np.roll(Q, -1, axis=1)]
    valid = np.flatnonzero((perimeter.min(axis=1) >= 0) &
                           ((perimeter > 0).sum(axis=1) == 2))
    assert not np.any((perimeter == 0).all(axis=1))
    cert = conflicts(valid, perimeter)
    matching = maximum(cert)
    verify(matching, cert, order, h)
    sizes.append(len(matching))
    print(f"h={h:2}  conflicts={len(cert):5}  maximum_matching={len(matching):3}"
          f"  cross_blue_at_most={380-len(matching)}", flush=True)

print("survivors:", [h for h, s in enumerate(sizes) if s < 98])

# Look for a single reproducible exclusion certificate for all 20 layouts.
# A five-tuple not containing both A_i and B_i keeps the same order for every h.
labels = order[Q[valid]]
slots = np.sort(np.where(labels < 19, labels, labels-19), axis=1)
stable = valid[(np.diff(slots, axis=1) > 0).all(axis=1)]
common = conflicts(stable, perimeter)
used = set()
greedy = []
for x, y in sorted(common):
    if x not in used and y not in used:
        greedy.append((x, y))
        used.update((x, y))
shared = greedy if len(greedy) >= 98 else maximum(common)
for h in range(20):
    verify(shared, common, order, h)
print(f"common_conflicts={len(common)} lexicographic_greedy={len(greedy)}"
      f" shared_verified_matching={len(shared)}")
if shared:
    x, y = shared[0]
    print("first shared pair:", (x, y), "witness labels (B_j=19+j):",
          order[Q[common[x,y]]].tolist())
```
