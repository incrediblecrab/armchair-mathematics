```python
from fractions import Fraction
from itertools import combinations
import networkx as nx

B = 10**6  # Spectral interval endpoints are integers in units of 1/B.

def greedy(degrees):
    p = [-1]
    for v, d in enumerate(degrees):
        assert v < len(p)
        p.extend([v] * (d - int(v != 0)))
    assert len(p) == len(degrees)
    return p

def subtrees(p, x):
    s = x.copy()
    for v in range(len(p) - 1, 0, -1):
        s[p[v]] += s[v]
    return s

def distance_product(p, x):
    s = subtrees(p, x)
    y = [sum(s[1:])]
    for v in range(1, len(p)):
        y.append(y[p[v]] + s[0] - 2*s[v])
    return y

def enclosure(p):
    x = [1] * len(p)
    for j in range(128):
        y = distance_product(p, x)
        lo = min(B*a // b for a, b in zip(y, x))
        hi = max((B*a + b - 1) // b for a, b in zip(y, x))
        if hi - lo <= 2:
            return lo, hi, j  # Outward-rounded Collatz bounds, x = D^j 1.
        x = y
    raise ArithmeticError("Collatz bounds did not converge")

def marker_key_function(p):
    H = nx.Graph((p[v], v) for v in range(1, len(p)))
    centers = nx.center(H)
    adj = [tuple(H[v]) for v in range(len(p))]
    def key(i, j):
        def branch(v, parent):
            return (v == i or v == j,
                    tuple(sorted(branch(w, v) for w in adj[v] if w != parent)))
        if len(centers) == 1:
            return (branch(centers[0], -1),)
        a, b = centers
        return tuple(sorted((branch(a, b), branch(b, a))))
    return key

for k in range(7, 12):
    n, m = 4*k + 2, k + 1
    C = greedy([5]*k + [1]*(n-k))
    G = greedy([5]*(k-1) + [3, 3] + [1]*(n-m))
    cl, cu, cj = enclosure(C)
    gl, gu, gj = enclosure(G)
    greedy_key = marker_key_function(G[:m])(m-2, m-1)
    skeletons = raw = unique = mean_pruned = spectral_excluded = 0
    minW = None
    evaluated = []
    reversals = []
    overlaps = []

    for H in nx.nonisomorphic_trees(m):
        skeletons += 1
        if max(dict(H.degree()).values()) > 5:
            continue
        edges = list(nx.bfs_edges(H, 0))
        order = [0] + [v for u, v in edges]
        idx = {v: i for i, v in enumerate(order)}
        p = [-1] + [idx[u] for u, v in edges]
        deg = [H.degree(v) for v in order]
        key = marker_key_function(p)
        seen = set()
        for i, j in combinations((v for v in range(m) if deg[v] <= 3), 2):
            raw += 1
            sig = key(i, j)
            if sig in seen:
                continue
            seen.add(sig)
            unique += 1
            leaves = [(3 if v in (i, j) else 5) - deg[v] for v in range(m)]
            s = subtrees(p, [1+a for a in leaves])
            assert s[0] == n
            W = (n-m)*(n-1) + sum(t*(n-t) for t in s[1:])
            minW = W if minW is None else min(minW, W)
            above_C = 2*W*B > n*cu
            mean_pruned += int(above_C)
            if 2*W*B > n*max(cu, gu):
                continue  # Cannot beat either C or the split-sequence incumbent G.
            T = p + [v for v, a in enumerate(leaves) for _ in range(a)]
            assert sum(distance_product(T, [1]*n)) == 2*W
            lo, hi, power = enclosure(T)
            record = (lo, hi, power, tuple(p[1:]), (i, j), sig == greedy_key)
            evaluated.append(record)
            if not above_C:
                if lo > cu:
                    spectral_excluded += 1
                elif hi < cl:
                    reversals.append(record)
                else:
                    overlaps.append(record)

    assert unique == mean_pruned + spectral_excluded + len(reversals) + len(overlaps)
    assert any(r[-1] for r in evaluated)
    best_lo = min(r[0] for r in evaluated)
    best_hi = min(r[1] for r in evaluated)
    assert best_hi <= gu
    finalists = [r for r in evaluated if r[0] <= best_hi]
    print(f"n={n} skeletons={skeletons} feasible_markings={raw} nonisomorphic={unique}")
    print("C interval and power:", (cl, cu, cj), "min W:", minW,
          "min mean:", Fraction(2*minW, n))
    print("excluded by mean / then Collatz:", mean_pruned, spectral_excluded,
          "reversals / unresolved:", len(reversals), len(overlaps))
    print("minimum split interval:", (best_lo, best_hi),
          "certified gap >=", Fraction(best_lo-cu, B))
    print("finalists (lo,hi,power,parents of 1..k,degree-3 pair,is greedy):", finalists)
    if reversals or overlaps:
        print("first reversal:", reversals[:1], "first unresolved:", overlaps[:1])
```
