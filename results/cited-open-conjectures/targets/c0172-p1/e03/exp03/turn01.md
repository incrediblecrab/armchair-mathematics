```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import numpy as np
from pysat.solvers import Solver

def neighbors(n, edges):
    N = [set() for _ in range(n)]
    for u, v in edges:
        assert u != v
        N[u].add(v)
        N[v].add(u)
    return N

def sees(N, c):
    return [len({c[u] for u in row}) for row in N]

def good(N, c):
    return all(s >= min(3, len(row)) for s, row in zip(sees(N, c), N))

seed = neighbors(6, [(p, r) for p in (0, 1) for r in range(2, 6)] + [(2, 3), (4, 5)])
print("seed labeled counts:", {k: sum(good(seed, c) for c in product(range(k), repeat=6))
                              for k in (4, 5)}, flush=True)

def stack(n):
    faces = set(combinations(range(4), 3))
    for v in range(4, n):
        f = tuple(range(v-3, v))
        faces.remove(f)
        faces.update((a, b, v) for a, b in combinations(f, 2))
    inc = defaultdict(list)
    for f in sorted(faces):
        for u, v in combinations(f, 2):
            inc[u, v].append(next(w for w in f if w not in (u, v)))
    assert all(len(s) == 2 for s in inc.values())
    assert set(inc) == {(i, j) for i in range(n) for j in range(i+1, min(i+4, n))}
    return inc

# Each factor is the exact truth table for one final open neighborhood,
# with the colors of the four rim vertices substituted.
@lru_cache(None)
def truth(k, mask, threshold):
    axes = np.ogrid[tuple(slice(0, 4) for _ in range(k))] if k else []
    m = np.uint8(mask)
    for ax in axes:
        m = m | (1 << ax).astype(np.uint8)
    return np.array([i.bit_count() >= threshold for i in range(16)], dtype=np.int64)[m]

def aligned(f, src, dst):
    return f.reshape(tuple(4 if v in src else 1 for v in dst))

def closing_table(N, fixed):
    n = len(N) - 2
    factors = []
    for row in N:
        scope = tuple(sorted(row - fixed.keys()))
        mask = 0
        for u in row & fixed.keys():
            mask |= 1 << fixed[u]
        t = truth(len(scope), mask, min(3, len(row)))
        if not t.any():
            return np.zeros((4, 4), dtype=np.int64)
        if not t.all():
            factors.append((scope, t))
    remaining = set(range(n)) - fixed.keys()
    scalar = 1
    while remaining:
        def cost(v):
            return len({u for s, _ in factors if v in s for u in s}), v
        v = min(remaining, key=cost)
        remaining.remove(v)
        block = [(s, f) for s, f in factors if v in s]
        if not block:
            scalar *= 4
            continue
        factors = [(s, f) for s, f in factors if v not in s]
        union = tuple(sorted({u for s, _ in block for u in s}))
        joint = 1
        for s, f in block:
            joint = joint * aligned(f, s, union)
        reduced = joint.sum(axis=union.index(v))
        scope = tuple(u for u in union if u != v)
        if scope:
            factors.append((scope, reduced))
        else:
            scalar *= int(reduced)
    out = np.full((4, 4), scalar, dtype=np.int64)
    for s, f in factors:
        out *= aligned(f, s, (n, n+1))
    return out

def sat_witness(N, fixed):
    def lit(v, c):
        return 4*v+c+1
    with Solver(name="g3") as sol:
        for v, row in enumerate(N):
            sol.add_clause([lit(v, c) for c in range(4)])
            for a, b in combinations(range(4), 2):
                sol.add_clause([-lit(v, a), -lit(v, b)])
            t = min(3, len(row))
            if t:
                for forbidden in combinations(range(4), t-1):
                    sol.add_clause([lit(u, c) for u in sorted(row)
                                    for c in range(4) if c not in forbidden])
        if not sol.solve(assumptions=[lit(v, c) for v, c in fixed.items()]):
            return None
        pos = set(sol.get_model())
        colors = [next(c for c in range(4) if lit(v, c) in pos) for v in range(len(N))]
        assert good(N, colors)
        return colors

worst = None
for n in range(12, 19):
    inc = stack(n)
    totals, supports = [], Counter()
    for (u, v), (s, t) in sorted(inc.items()):
        rim = (u, s, v, t)
        base = set(inc) - {(u, v)}
        for i, d in product(range(4), (1, -1)):
            p, x, q, y = order = tuple(rim[(i+d*j) % 4] for j in range(4))
            # x=r1, y=r2; n=r0 and n+1=r3. Outer face: p,r3,q,r0.
            edges = base | {(h, z) for h in (p, q) for z in (n, n+1)} | {(x, n), (y, n+1)}
            assert len(edges) == 3*(n+2)-7
            N = neighbors(n+2, edges)
            assert N[n] == {p, q, x} and N[n+1] == {p, q, y}
            tabs = [closing_table(N, {p:0, q:1, x:2, y:c}) for c in (2, 3)]
            count = sum(int(a.sum()) for a in tabs)
            support = sum(int(np.count_nonzero(a)) for a in tabs)
            totals.append(count)
            supports[support] += 1
            if worst is None or count < worst[0]:
                worst = (count, n, (u, v), order, [a.tolist() for a in tabs], N)
            if not count:
                assert sat_witness(N, {}) is None
                print("ZERO:", n, (u, v), order, "edges", sorted(edges), flush=True)
                raise SystemExit
    assert len(totals) == 8*(3*n-6)
    print("stack order, identifications, min/max normalized maps, supported-word histogram:",
          n, len(totals), (min(totals), max(totals)), sorted(supports.items()), flush=True)

count, n, e, (p, x, q, y), tabs, N = worst
c = sat_witness(N, {p:0, q:1, x:2})
assert c is not None
print("minimum case: normalized maps, n, deleted edge, (p,r1,q,r2), tables [r2=2,3]:",
      count, n, e, (p, x, q, y), tabs)
print("independent SAT witness in stack order then r0,r3:", c, "neighbor color counts:", sees(N, c))
```
