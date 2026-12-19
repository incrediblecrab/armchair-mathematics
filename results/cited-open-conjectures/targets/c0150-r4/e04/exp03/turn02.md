```python
from math import comb
import numpy as np

def adjacency(neighborhoods, mask):
    c = 8
    g = [[] for _ in range(c + len(neighborhoods))]
    def edge(u, v):
        g[u].append(v)
        g[v].append(u)
    for j, b in enumerate(neighborhoods, c):
        for i in range(c):
            if b >> i & 1:
                edge(i, j)
    for i in range(c):
        for _ in range(2 + (mask >> i & 1)):
            v = len(g)
            g.append([])
            edge(i, v)
    return g

def stable_prefix(g, K):
    # No coloring of weight <= K uses a color greater than K.
    def visit(u, parent):
        rows = np.eye(K + 1, dtype=object)  # row i starts with q^i
        for v in g[u]:
            if v == parent:
                continue
            child = visit(v, u)
            total = child.sum(axis=0)
            for i in range(K + 1):
                rows[i] = np.convolve(rows[i], total - child[i])[:K + 1]
        return rows
    return visit(0, -1).sum(axis=0).tolist()

B1 = (6, 11, 24, 96, 161)
B2 = (7, 9, 48, 80, 145)
for B, a, b in [(B1, 37, 138), (B2, 35, 146),
                (B1, 117, 206), (B2, 107, 186)]:
    g, h = adjacency(B, a), adjacency(B, b)
    n = len(g)
    assert n == len(h)
    bound = comb(n, 2)
    K = 24
    while True:
        x, y = stable_prefix(g, K), stable_prefix(h, K)
        k = next((i for i in range(K + 1) if x[i] != y[i]), None)
        if k is not None:
            print("order, neighborhoods, masks, first unequal degree, exact coefficients:",
                  n, B, (a, b), k, (x[k], y[k]), flush=True)
            break
        if K == bound:
            raise AssertionError("Exact equality contradicts the unequal modular residues")
        K = min(2*K, bound)
```
