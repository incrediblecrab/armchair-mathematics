```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, groupby

import networkx as nx
import numpy as np

V = range(12)
A = []
for i in V:
    for j, k in combinations([v for v in V if v != i], 2):
        d = [4] * 12
        d[i], d[j], d[k] = 2, 6, 6
        A.append(d)
B = [[3 if v in low else 5 for v in V] for low in combinations(V, 5)]
profiles = [np.array(x, dtype=np.int64) for x in (A, B)]
assert [len(x) for x in profiles] == [660, 792]

def orbit_codes(H, centers, d):
    # For this fixed core, pack degrees in canonical order, sorting codes
    # among children with the same uncolored rooted shape.
    def pack(base, children):
        shape, size = [], 0
        for s, group in groupby(sorted(children, key=lambda x: x[0]), key=lambda x: x[0]):
            group = list(group)
            width = group[0][1]
            codes = [x[2] for x in group]
            if len(codes) > 1:
                codes = np.sort(np.stack(codes), axis=0)
            for code in codes:
                base = (base << (3 * width)) | code
                shape.append(s)
                size += width
        return tuple(shape), size, base

    def visit(v, parent):
        shape, size, code = pack(d[:, v], [visit(w, v) for w in H[v] if w != parent])
        return shape, size + 1, code

    if len(centers) == 1:
        return visit(centers[0], None)[2]
    u, v = centers
    return pack(np.zeros(len(d), dtype=np.int64), [visit(u, v), visit(v, u)])[2]

raw = [Counter(), Counter()]
unlabelled = [Counter(), Counter()]

def tally(hist, values):
    keys, counts = np.unique(values, return_counts=True)
    hist.update(dict(zip(keys.tolist(), counts.tolist())))

for ncores, H in enumerate(nx.nonisomorphic_trees(12), 1):
    h = np.array([H.degree(v) for v in V])
    u, v = np.array(list(H.edges)).T
    centers = nx.center(H)
    for i, assignments in enumerate(profiles):
        d = assignments[np.all(assignments >= h, axis=1)]
        if not len(d):
            continue
        leaves = d - h
        assert np.all(leaves.sum(axis=1) == 28)
        # e = 4096 E(T), including both pendant and core edges.
        e = (leaves * (1 << (11 - d))).sum(axis=1)
        e += (1 << (12 - d[:, u] - d[:, v])).sum(axis=1)
        if i == 0:
            adjacent_sixes = np.any((d[:, u] == 6) & (d[:, v] == 6), axis=1)
            assert np.array_equal(e % 2, adjacent_sixes)
        tally(raw[i], e)
        _, representatives = np.unique(orbit_codes(H, centers, d), return_index=True)
        tally(unlabelled[i], e[representatives])

assert ncores == 551
print("cores:", ncores)
for label, (a, b) in [("assignments", raw), ("nonisomorphic trees", unlabelled)]:
    adjacent = sum(count for e, count in a.items() if e % 2)
    pairs = sum(count * b[e - 9] for e, count in a.items())
    print(label, "A,B:", a.total(), b.total(), "all cross-pairs:", a.total() * b.total())
    print("  adjacent-sixes A:", adjacent, "cross-pairs after adjacency:", adjacent * b.total())
    print("  distinct E buckets A,B:", len(a), len(b), "pairs after exact E condition:", pairs)

# [q^2]R = L + (L^2-Q)/2 + 3E, with L=sum 2^(-deg), Q=sum 4^(-deg).
# The 3E comes from two-vertex components (2E) and the correction
# for adjacent pairs of singleton components (E).
for label, degrees, hist in zip("AB", [A[0], B[0]], raw):
    weights = [Fraction(1, 2**d) for d in [1] * 28 + degrees]
    L, Q = sum(weights), sum(w*w for w in weights)
    c = 4096 * (L + (L*L - Q)/2)
    assert c.denominator == 1
    print(label, "L:", L, "Q:", Q, "4096*[q^2]R =", int(c), "+ 3e")
    print("  e mod 3:", sorted({e % 3 for e in hist}),
          "4096*[q^2]R mod 9:", sorted({(int(c) + 3*e) % 9 for e in hist}))

assert not any(e - 9 in raw[1] for e in raw[0])
print("Pairs reaching M: 0; pairs reaching N: 0.")
```
