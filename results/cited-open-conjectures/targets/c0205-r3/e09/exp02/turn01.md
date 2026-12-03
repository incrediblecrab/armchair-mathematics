```python
from itertools import combinations
from functools import lru_cache
from random import Random
import numpy as np

n, k = 18, 4
V = range(n)
F = (1 << n) - 1
pop = np.array([s.bit_count() for s in range(F + 1)], dtype=np.int8)
valid = (pop >= 1) & (pop <= n - k)
arcs = [(u, v) for u in V for v in V if u != v and (u < 4 or v < 4 or u < v)]
live_sets = [F ^ sum(1 << v for v in S)
             for t in range(k) for S in combinations(V, t)]
assert len(arcs) == 215 and len(live_sets) == 988

def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def unions(rows, initial=0):
    a = np.empty(1 << len(rows), dtype=np.int32)
    a[0] = initial
    for j, r in enumerate(rows):
        h = 1 << j
        np.bitwise_or(a[:h], r, out=a[h:2*h])
    return a

def witness(B, u, v):
    # Deleting (u,v) shrinks N(I) iff u is the only row of I touching v.
    # Among those I, exactly the tight ones witness indispensability.
    b = 1 << v
    assert B[u] & b
    free = [i for i in V if not B[i] & b]
    a = unions([B[i] for i in free], B[u])
    t = pop[:len(a)]
    hits = np.flatnonzero((t + 1 <= n - k) & (pop[a] == t + 1 + k))
    if not hits.size:
        return 0
    return (1 << u) | sum(1 << free[j] for j in members(int(hits[0])))

def transpose(rows):
    return [sum(1 << i for i in V if rows[i] & (1 << j)) for j in V]

def reach(rows, start, live):
    seen = todo = start
    while todo:
        b = todo & -todo
        new = rows[b.bit_length() - 1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def optimize(allowed, bad):
    order = sorted(V, key=lambda u: (allowed[u].bit_count(), u))

    @lru_cache(None)
    def dp(used):
        if used == F:
            return 0, 1
        u = order[used.bit_count()]
        best, count = n + 1, 0
        for v in members(allowed[u] & ~used):
            b = 1 << v
            cost, ways = dp(used | b)
            if ways:
                best = min(best, cost + bool(bad[u] & b))
                count += ways
        return best, count

    opt, count = dp(0)
    assert count
    m, used = [-1] * n, 0
    for u in order:
        for v in members(allowed[u] & ~used):
            b = 1 << v
            cost, ways = dp(used | b)
            if ways and cost + bool(bad[u] & b) == dp(used)[0]:
                m[u], used = v, used | b
                break
    assert used == F
    dp.cache_clear()
    return opt, count, m

closest = None
print("seed arcs forced_P_mask admissible_matchings original optimal Hall_def Hall_I Hall_N")
for seed in range(32):
    B = [1 << i for i in V]
    for u, v in arcs:
        B[u] |= 1 << v
    order = arcs.copy()
    Random(seed).shuffle(order)
    for u, v in order:
        if not witness(B, u, v):
            B[u] ^= 1 << v

    assert np.all((pop[unions(B)] - pop)[valid] >= k)
    W = {(u, v): witness(B, u, v) for u in V for v in members(B[u])}
    dispensable = [(u, v) for (u, v), I in W.items() if not I]
    assert all(u == v and u < 4 for u, v in dispensable)
    forced = sum(1 << u for u, v in dispensable)
    allowed = [(1 << u) if forced & (1 << u) else B[u] & ~forced for u in V]
    lowcols = sum(1 << v for v, col in enumerate(transpose(B)) if col.bit_count() == 5)
    bad = [lowcols if row.bit_count() == 5 else 0 for row in B]
    orig = sum(bool(bad[u] & (1 << u)) for u in V)
    opt, count, m = optimize(allowed, bad)
    assert opt <= orig

    # An independently checkable lower bound: remove all cost-one pairs
    # after enforcing the forced matching edges, and exhibit a Hall deficit.
    zeroN = unions([allowed[u] & ~bad[u] for u in V])
    deficit = pop - pop[zeroN]
    I = int(np.argmax(deficit))
    J, d = int(zeroN[I]), int(deficit[I])
    assert (d > 0) == (opt > 0) and d <= opt

    inv = {v: u for u, v in enumerate(m)}
    D = [sum(1 << inv[v] for v in members(B[u]) if v != m[u]) for u in V]
    T = transpose(D)
    assert opt == sum(D[u].bit_count() == T[u].bit_count() == 4 for u in V)
    for live in live_sets:
        root = live & -live
        assert reach(D, root, live) == reach(T, root, live) == live

    cuts = []
    for u in V:
        for v in members(D[u]):
            shore = W[u, m[v]]
            assert shore & (1 << u) and not shore & (1 << v)
            neighbors = 0
            for x in members(shore):
                neighbors |= D[x] & ~(1 << v) if x == u else D[x]
            S = neighbors & ~shore
            assert S.bit_count() == 3 and not S & (1 << v)
            cuts.append((u, v, S, shore))
    print(seed, len(cuts), forced, count, orig, opt, d, I, J, flush=True)
    if closest is None or opt < closest[0]:
        closest = (opt, seed, m, D, cuts, I, J)

opt, seed, m, D, cuts, I, J = closest
print("closest: seed", seed, "cost", opt, "matching row->old column", m)
print("contracted outgoing masks", D, "strong deletion cases", len(live_sets),
      "arcs with three-vertex cuts", len(cuts))
if opt == 0:
    print("certificates (tail,head,separator_mask,tail_shore_mask)", cuts)
else:
    print("zero-cost Hall witness rows", list(members(I)), "neighbors", list(members(J)))
```
