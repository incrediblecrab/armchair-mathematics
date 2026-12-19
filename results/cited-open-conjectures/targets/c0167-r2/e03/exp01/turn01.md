```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx
import numpy as np
import sympy as sp

# Enumerate true-twin-reduced cores. Test all clique multiplicities at once
# when the core spectrum supplies a uniform lower bound on Delta.
x = sp.Symbol("x")
Q = sp.Rational
atlas = nx.graph_atlas_g()

def rows(G):
    return tuple(sum(1 << j for j in G[i]) for i in range(len(G)))

def cores():
    for G in atlas:
        if len(G) >= 4:
            yield rows(G)
    # Every 8-vertex graph occurs: delete any minimum-degree vertex.
    # This can repeat graphs, so report distinct spectra, not graph counts.
    for G in atlas:
        if len(G) != 7:
            continue
        a = rows(G)
        for mask in range(1, 128):
            d = mask.bit_count()
            b = tuple(a[i] | (((mask >> i) & 1) << 7) for i in range(7))
            if all(r.bit_count() >= d for r in b):
                yield b + (mask,)

def triple_classes(a):
    n = len(a)
    for S in combinations(range(n), 3):
        if any((a[u] >> v) & 1 for u, v in combinations(S, 2)):
            continue
        cells = [[] for _ in range(8)]
        for v in range(n):
            if v not in S:
                cells[sum(((a[v] >> s) & 1) << i for i, s in enumerate(S))].append(v)
        return S, cells
    return None

def admissible_cuts(a, cells):
    if cells[0]:  # e_v is a null direction of the restricted form
        return False
    for cell in cells:
        if any(not ((a[u] >> v) & 1) for u, v in combinations(cell, 2)):
            return False
    for c, d in combinations(cells, 2):
        mask = sum(1 << v for v in d)
        cut = [a[u] & mask for u in c]
        if any((p & ~q) and (q & ~p) for p, q in combinations(cut, 2)):
            return False
    return True

def connected(a):
    seen = 1
    while True:
        t = seen
        for i, r in enumerate(a):
            if (seen >> i) & 1:
                t |= r
        if t == seen:
            return t == (1 << len(a)) - 1
        seen = t

def polynomial(a):
    # Faddeev-LeVerrier, integer-only, matrix order <= 8.
    n = len(a)
    A = np.array([[(r >> j) & 1 for j in range(n)] for r in a], dtype=np.int64)
    M = np.eye(n, dtype=np.int64)
    cs = [1]
    for k in range(1, n + 1):
        M = A @ M
        tr = int(M.trace())
        assert tr % k == 0
        cs.append(-tr // k)
        M.flat[::n+1] += cs[-1]
    return tuple(cs)

def nonnegative(cs):
    s = [c > 0 for c in cs if c]
    zeros = len(cs) - 1 - max(i for i, c in enumerate(cs) if c)
    # Descartes is exact for a real-rooted polynomial.
    return zeros + sum(p != q for p, q in zip(s, s[1:]))

@lru_cache(None)
def uniform_bound(cs):
    intervals = sp.Poly.from_list(list(cs), gens=x).intervals(eps=Q(1, 4096))
    roots = [ab for ab, mult in intervals for _ in range(mult)][::-1]
    # At weights w>=1 the shifted quotient is W^(1/2)(A+I)W^(1/2).
    # Its positive eigenvalues move up and its negative ones move down
    # (min-max with denominator y^T W^(-1)y). Extra twin modes are -1.
    # Bound g(g-1) by -1/4 and each tail contribution by its feasible minimum.
    b = -Q(1, 4)
    for lo, hi in roots[2:]:
        if hi <= -1:
            b += hi * (hi + 1)
        elif lo >= -Q(1, 2):
            b += lo * (lo + 1)
        else:
            b -= Q(1, 4)
    return b

spec = defaultdict(dict)
for a in cores():
    n = len(a)
    if len({r | (1 << i) for i, r in enumerate(a)}) != n or not connected(a):
        continue
    sc = triple_classes(a)
    if sc is None or not admissible_cuts(a, sc[1]):
        continue
    cs = polynomial(a)
    # With an independent triple this is exactly the negative-definite
    # kernel test, including the case rank(B)<3 and adjacency zero modes.
    if nonnegative(cs) == 3:
        spec[n].setdefault(cs, a)

for n, reps in sorted(spec.items()):
    ranked = sorted((uniform_bound(cs), cs, a) for cs, a in reps.items())
    print("order", n, "distinct eligible core spectra", len(ranked),
          "certified for ALL clique multiplicities", sum(b >= 0 for b, _, _ in ranked))
    for b, cs, a in ranked[:2]:
        print("  lower_bound_Delta", b, "charpoly", cs, "adjacency_row_masks", a,
              "S/classes", triple_classes(a))
```
