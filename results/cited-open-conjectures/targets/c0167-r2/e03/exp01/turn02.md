```python
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx
import numpy as np
import sympy as sp

x = sp.Symbol("x")
Q = sp.Rational

def masks(G):
    return tuple(sum(1 << v for v in G[u]) for u in range(len(G)))

def cores():
    for G in nx.graph_atlas_g():
        n = len(G)
        if n < 4:
            continue
        a = masks(G)
        yield a
        if n == 7:
            # Deleting a minimum-degree vertex proves coverage at order 8.
            for p in range(1, 128):
                d = p.bit_count()
                b = tuple(r | (((p >> i) & 1) << 7) for i, r in enumerate(a))
                if all(r.bit_count() >= d for r in b):
                    yield b + (p,)

def connected(a):
    s = 1
    while True:
        t = s
        for i, r in enumerate(a):
            if (s >> i) & 1:
                t |= r
        if s == t:
            return s == (1 << len(a)) - 1
        s = t

def triple(a):
    for S in combinations(range(len(a)), 3):
        if any((a[u] >> v) & 1 for u, v in combinations(S, 2)):
            continue
        cells = [[] for _ in range(8)]
        for v, r in enumerate(a):
            if v not in S:
                cells[sum(((r >> u) & 1) << j for j, u in enumerate(S))].append(v)
        return S, cells
    return None

def nested(a, cells):
    if cells[0]:
        return False
    for cell in cells:
        if any(not ((a[u] >> v) & 1) for u, v in combinations(cell, 2)):
            return False
    for c, d in combinations(cells, 2):
        m = sum(1 << v for v in d)
        cut = [a[u] & m for u in c]
        if any((p & ~q) and (q & ~p) for p, q in combinations(cut, 2)):
            return False
    return True

def charpoly(a):
    n = len(a)
    A = np.array([[(r >> j) & 1 for j in range(n)] for r in a], dtype=np.int64)
    M = np.eye(n, dtype=np.int64)
    cs = [1]
    for k in range(1, n + 1):
        M = A @ M
        tr = int(M.trace())
        assert tr % k == 0
        cs.append((-tr) // k)
        M.flat[::n+1] += cs[-1]
    return tuple(cs)

def nnonnegative(cs):
    signs = [c > 0 for c in cs if c]
    nullity = len(cs) - 1 - max(i for i, c in enumerate(cs) if c)
    return nullity + sum(u != v for u, v in zip(signs, signs[1:]))

@lru_cache(None)
def all_weights_bound(cs):
    ints = sp.Poly.from_list(list(cs), gens=x).intervals(eps=Q(1, 65536))
    roots = [iv for iv, mult in ints for _ in range(mult)][::-1]
    # The shifted quotient is W^(1/2)(I+A)W^(1/2). Each positive
    # shifted root increases weakly, and each negative one decreases
    # weakly, by min-max with denominator y^T W^(-1)y. Twin modes
    # equal -1 before shifting and contribute zero to Delta.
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
    sc = triple(a)
    if sc is None or not nested(a, sc[1]):
        continue
    cs = charpoly(a)
    if nnonnegative(cs) == 3:
        spec[n].setdefault(cs, a)

for n, reps in sorted(spec.items()):
    ranked = sorted((all_weights_bound(cs), cs, a) for cs, a in reps.items())
    pending = [(b, cs, a) for b, cs, a in ranked if b < 0]
    print("order", n, "eligible spectra", len(ranked),
          "excluded for all positive clique multiplicities", len(ranked) - len(pending),
          "unresolved", len(pending))
    b, cs, a = ranked[0]
    print("  weakest uniform Delta certificate:", b,
          "charpoly:", cs, "row masks:", a, "triple/classes:", triple(a))
    for b, cs, a in pending[1:5]:
        print("  additional unresolved:", b, cs, a)
```
