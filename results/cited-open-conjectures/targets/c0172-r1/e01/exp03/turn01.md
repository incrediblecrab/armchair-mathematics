```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import numpy as np

def edge(u, v):
    return tuple(sorted((u, v)))

def collar(m, runs, centered):
    # Labels: inner a_i, then t_i, then extras in arc order, then cap centers.
    faces, outer = [], set()
    n = 2 * m
    for i, k in enumerate(runs):
        arc = [m + (i - 1) % m, *range(n, n + k), m + i]
        n += k
        for u, v in zip(arc, arc[1:]):
            outer.add(edge(u, v))
            faces.append((i, u, v))
        faces.append((i, (i + 1) % m, m + i))
    for j in range(1, m - 1):
        tri = (0, j, j + 1)
        if centered:
            faces.extend((u, v, n) for u, v in combinations(tri, 2))
            n += 1
        else:
            faces.append(tri)
    incidences = Counter(edge(u, v) for tri in faces for u, v in combinations(tri, 2))
    assert {e for e, k in incidences.items() if k == 1} == outer
    assert all(k == (1 if e in outer else 2) for e, k in incidences.items())
    assert len(incidences) == 3 * n - 3 - len(outer)
    adj = [set() for _ in range(n)]
    for u, v in incidences:
        adj[u].add(v)
        adj[v].add(u)
    assert min(map(len, adj)) >= 3
    return adj

def cap_symmetries(m):
    # Every square or pentagon triangulation is dihedrally equivalent to this fan.
    diag = {edge(0, j) for j in range(2, m - 1)}
    for offset, sign in product(range(m), (1, -1)):
        p = tuple((offset + sign * i) % m for i in range(m))
        if {edge(p[u], p[v]) for u, v in diag} == diag:
            yield p

def count(adj):
    n = len(adj)
    q = 1 << (n - 1)
    words = np.arange(q, dtype=np.int64) << 1  # bit at vertex 0 always zero
    ok = np.ones(q, dtype=bool)
    for nbrs in adj:
        mask = sum(1 << u for u in nbrs)
        seen = words & mask
        ok &= (seen != 0) & (seen != mask)
    sol = np.flatnonzero(ok)
    s = len(sol)
    f = ok.astype(np.int64)
    h = 1
    while h < q:
        a = f.reshape(-1, 2 * h)
        left = a[:, :h].copy()
        right = a[:, h:]
        np.add(left, right, out=a[:, :h])
        np.subtract(left, right, out=right)
        h *= 2
    # Parseval gives sum |fhat|^3 <= q*s^2 <= 2^51, so int64 is exact.
    numerator = int((f * f * f).sum())
    T, rem = divmod(numerator, q)
    assert rem == 0 and 0 <= T <= s*s and T % 6 == 0

    witness = None
    if T:
        for x in sol:
            partners = sol[ok[sol ^ x]]
            if len(partners):
                X, Y = int(x) << 1, int(partners[0]) << 1
                witness = tuple(((X >> v) & 1) + 2*((Y >> v) & 1) for v in range(n))
                break
        assert witness is not None
        assert all(len({witness[u] for u in nbrs}) >= 3 for nbrs in adj)
    else:
        assert all(not ok[sol ^ x].any() for x in sol)
    if n == 8:
        direct = sum(all(len({c[u] for u in nbrs}) >= 3 for nbrs in adj)
                     for tail in product(range(4), repeat=n - 1) for c in [(0,) + tail])
        assert direct == T
        print("direct four-color control, n=8: T =", direct)
    return s, T, witness

rows = []
for m, centered in product((4, 5), (False, True)):
    perms = list(cap_symmetries(m))
    group = []
    eligible = 0
    for runs in product(range(3), repeat=m):
        n = 2*m + sum(runs) + centered*(m - 2)
        if n > 18:
            continue
        eligible += 1
        orbit = {tuple(runs[i] for i in p) for p in perms}
        if runs != min(orbit):
            continue
        adj = collar(m, runs, centered)
        assert len(adj) == n
        s, T, witness = count(adj)
        row = dict(m=m, centers=centered, runs=runs, n=n, S=s, T=T,
                   ratio=Fraction(T, s*s) if s else None,
                   orbit=len(orbit), witness=witness)
        group.append(row)
        if not T:
            print("ZERO, directly checked:", row, "adjacency:", [sorted(a) for a in adj])
    assert sum(r["orbit"] for r in group) == eligible
    rows.extend(group)
    print("m, centers, fixed-cap labeled patterns, orbit reps, zeros:",
          m, centered, eligible, len(group), sum(r["T"] == 0 for r in group))
    print("  S range:", min(r["S"] for r in group), max(r["S"] for r in group),
          "T range:", min(r["T"] for r in group), max(r["T"] for r in group))
    positive_s = [r for r in group if r["S"]]
    if positive_s:
        print("  least compatible:", min(positive_s, key=lambda r: r["ratio"]))
print("total representatives:", len(rows), "least T:", min(rows, key=lambda r: r["T"]))
```
