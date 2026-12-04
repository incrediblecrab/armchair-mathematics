```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def tile(sizes, masks):
    n = sum(sizes)
    off = np.cumsum([0] + sizes)
    B = np.zeros((n, n), dtype=bool)
    adj = [np.array([[(m >> j) & 1 for j in range(sizes[i+1])]
                     for m in rows], dtype=bool) for i, rows in enumerate(masks)]
    prod = adj[0]
    for A in adj[1:]:
        prod = prod @ A
    for i, j in combinations(range(len(sizes)), 2):
        A = (adj[i] if j == i+1 else ~prod if (i, j) == (0, len(sizes)-1)
             else np.ones((sizes[i], sizes[j]), dtype=bool))
        B[off[i]:off[i+1], off[j]:off[j+1]] = A
    return B | B.T

def certificate(B, a, b):
    # Direct definition check on the supplied small tile.
    E = B.tolist()
    p = [(i//2 if i % 2 == 0 else a-1-i//2) for i in range(a)]
    counts = []
    for order in (p, [a-1-i for i in p]):
        edges = list(zip(order, order[1:]))
        counts.append(sum(all(not E[s[i]][s[j]] for i,j in edges)
                          for s in combinations(range(len(B)), a)))
    counts.append(sum(all(E[s[i-1]][s[i]] for i in range(b))
                      for s in combinations(range(len(B)), b)))
    return tuple(counts)

def endpoint_relations(B, b):
    # Entry (u,v) of H[h]: a strictly increasing internal blue path of h edges.
    U = np.triu(B, 1)
    H = [np.eye(len(B), dtype=bool)]
    for h in range(b-2):
        H.append(H[-1] @ U)
    return H

def independent_number(G):
    rows = [sum(1 << int(j) for j in np.flatnonzero(row)) for row in G]
    @lru_cache(None)
    def f(S):
        if not S:
            return 0
        vertices = [i for i in range(len(rows)) if S >> i & 1]
        v = max(vertices, key=lambda i: (rows[i] & S).bit_count())
        if not rows[v] & S:
            return len(vertices)
        T = S ^ (1 << v)
        return max(f(T), 1 + f(T & ~rows[v]))
    return f((1 << len(rows))-1)

cases = [
    (tile([7,5,7], [[0,31,31,0,31,0,31], [85]*5]), 9,3,12,4),
    (tile([5]*4, [[16,31,16,31,31],[30,30,24,26,0],[31,13,13,13,13]]),
     7,4,10,5)
]

for B, sa, sb, a, b in cases:
    n = len(B)
    cert = certificate(B, sa, sb)
    assert cert == (0,0,0)
    K = comb(2*n-a+2, 2) - int(B.sum())
    print("target", (a,b,2*n), "seed certificate", cert, "blue per tile",
          int(B.sum())//2, "required crossing", K, flush=True)
    orders = [(c,d) for c in range(n) for d in (1,-1)]
    H, cap = [], []
    for c,d in orders:
        p = [(c+d*i) % n for i in range(n)]
        A = B[np.ix_(p,p)]
        h = endpoint_relations(A,b)
        assert not np.any(h[-1] @ np.triu(A,1) & A)
        H.append(h)
        cap.append(independent_number(h[-1] | h[-1].T))
    rng = np.random.default_rng(4700+n)
    parts = []
    for _ in range(4):
        p = rng.permutation(n*n)
        parts.append((p[:len(p)//2],p[len(p)//2:]))
    bounds = Counter()
    survivors = []
    worst = None
    for i,A in enumerate(H):
        for j in range(i,len(H)):
            D = H[j]
            # Cell (x,y) conflicts with (x',y') if internal paths run
            # x -> x' and y' -> y, using b-2 internal edges altogether.
            G = np.kron(A[0],D[b-2].T)
            for h in range(1,b-1):
                G |= np.kron(A[h],D[b-2-h].T)
            G = G | G.T
            assert not G.diagonal().any()
            ub = n*min(cap[i],cap[j])
            for L,R in parts:
                m = maximum_bipartite_matching(csr_matrix(G[np.ix_(L,R)]),
                                               perm_type="column")
                matched = m >= 0
                assert len(set(m[matched])) == matched.sum()
                assert np.all(G[L[matched],R[m[matched]]])
                ub = min(ub, n*n-int(matched.sum()))
            weight = 1 if i == j else 2  # Exchanging tiles preserves feasibility.
            bounds[ub] += weight
            if worst is None or ub > worst[0]:
                worst = (ub,orders[i],orders[j])
            if ub >= K:
                survivors.append((orders[i],orders[j],ub))
    print("singleton path caps", sorted(Counter(cap).items()),
          "ordered pairs", sum(bounds.values()),
          "certified upper-bound range", (min(bounds),max(bounds)),
          "weakest bound and orders", worst,
          "pairs not excluded", sum(v for u,v in bounds.items() if u>=K),
          "first unresolved", survivors[:5], flush=True)
```
