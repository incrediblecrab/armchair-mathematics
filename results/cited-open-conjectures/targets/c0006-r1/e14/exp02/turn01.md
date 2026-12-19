```python
from itertools import combinations
import networkx as nx
import numpy as np

bits = "000011111111111110001000000001111111111110011111111111110101000011111111111111111111111111101010010001111111111000101111111111101011110111110000000111111000111111111000011111110111111111001111111000011110001111001010010101010000000"
assert len(bits) == 231
R = np.zeros((22, 22), dtype=np.int64)
for (i, j), bit in zip(combinations(range(22), 2), bits, strict=True):
    R[i, j] = int(bit)

def half(A):
    n = len(A)
    B = np.triu(np.ones_like(A), 1) - A
    F = B.copy()
    for step in (2, 3, 4, 5):
        if step % 2 == 0:
            F = B * (F.cumsum(axis=0) - F)
        else:
            F = B * (F[:, ::-1].cumsum(axis=1)[:, ::-1] - F)
    P = [None, np.eye(n, dtype=np.int64)]
    for t in range(2, 10):
        P.append(P[-1] @ A)
    ends = [None] + [[tuple(map(int, ij)) for ij in np.argwhere(T)] for T in P[1:]]
    return ends, int(B.sum()), int((P[9] * A).sum()), int(F.sum())

def conflicts(L, H, q):
    E = set()
    for t in range(1, 9):
        for a, b in L[t]:
            for c, d in H[9-t]:
                x, y = b*q+c, a*q+d
                assert x != y
                E.add((min(x, y), max(x, y)))
    return sorted(E)

full = half(R)
print("Full half: blue edges, red MC9, blue AP6:", full[1:])
print("Full half: endpoint-pair counts for 1..9 vertices:", list(map(len, full[0][1:])))
# In the full strict upper triangle, peel column minima, row maxima,
# column minima, row maxima. A survivor traces AP6 in reverse.
global_cap = sum(43-t for t in range(1, 5))
print("Global blue cap:", global_cap)
print("Deletion (1-based), placement of short half, blue crossing budget, "
      "distinct exclusions, greedy matching, maximum matching")
unresolved = []
sample = None
for v in range(22):
    keep = [i for i in range(22) if i != v]
    short = half(R[np.ix_(keep, keep)])
    for side, L, H, q in [('L', short, full, 22), ('R', full, short, 21)]:
        if L[2] or L[3] or H[2] or H[3]:
            print(v+1, side, "internal obstruction:", L[2:], H[2:])
            continue
        budget = min(82, global_cap - L[1] - H[1])
        E = conflicts(L[0], H[0], q)
        used, greedy = set(), []
        for x, y in E:
            if x not in used and y not in used:
                used.update((x, y))
                greedy.append((x, y))
        G = nx.Graph()
        G.add_edges_from(E)
        M = sorted(tuple(sorted(e)) for e in nx.max_weight_matching(G, maxcardinality=True))
        assert len({z for e in M for z in e}) == 2*len(M)
        assert set(M).issubset(G.edges) or all(G.has_edge(x, y) for x, y in M)
        print(v+1, side, budget, len(E), len(greedy), len(M))
        if len(M) <= budget:
            unresolved.append((v+1, side))
        elif sample is None:
            sample = (v+1, side, q, budget, M[:budget+1])
print("First matching certificate (zero-based row*q+column):", sample)
print("Placements still requiring a stronger test:", unresolved)
```
