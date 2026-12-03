```python
from collections import Counter
from functools import lru_cache
from random import Random

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def transpose(rows):
    cols = [0] * len(rows)
    for i, row in enumerate(rows):
        for j in bits(row):
            cols[j] |= 1 << i
    return cols

def expands(rows, required):
    unions = [0] * len(required)
    for s in range(1, len(required)):
        b = s & -s
        unions[s] = unions[s ^ b] | rows[b.bit_length() - 1]
        if unions[s].bit_count() < required[s]:
            return False
    return True

def greedy(n, seed, required):
    rows = [(1 << n) - 1] * n
    order = list(range(n * n))
    Random(seed).shuffle(order)
    for e in order:
        i, j = divmod(e, n)
        rows[i] ^= 1 << j
        if not expands(rows, required):
            rows[i] ^= 1 << j
    return rows

def optimize(rows, k):
    n = len(rows)
    full = (1 << n) - 1
    cols = transpose(rows)
    lowcols = sum(1 << j for j, c in enumerate(cols) if c.bit_count() == k + 1)
    paid = [r & lowcols if r.bit_count() == k + 1 else 0 for r in rows]

    # Integer assignment DP: minimum and maximum cost over perfect matchings.
    @lru_cache(None)
    def dp(used):
        if used == full:
            return 0, 0
        i = used.bit_count()
        lo, hi = n + 1, -1
        for j in bits(rows[i] & ~used):
            b = 1 << j
            a, z = dp(used | b)
            if z >= 0:
                w = int(bool(paid[i] & b))
                lo, hi = min(lo, w + a), max(hi, w + z)
        return lo, hi

    optimum, maximum = dp(0)
    assert maximum >= 0
    used, matching = 0, []
    for i in range(n):
        j = next(j for j in bits(rows[i] & ~used)
                 if int(bool(paid[i] & (1 << j))) + dp(used | (1 << j))[0] == dp(used)[0])
        matching.append(j)
        used |= 1 << j

    # A Hall deficit d in the zero-cost graph forces at least d paid edges.
    free = [r & ~p for r, p in zip(rows, paid)]
    nb = [0] * (1 << n)
    hall = (0, 0, 0)  # deficit, row mask, free-neighbor column mask
    for s in range(1, 1 << n):
        b = s & -s
        nb[s] = nb[s ^ b] | free[b.bit_length() - 1]
        d = s.bit_count() - nb[s].bit_count()
        if d > hall[0]:
            hall = (d, s, nb[s])
    assert hall[0] <= optimum
    return optimum, maximum, matching, hall

def reach(rows, start, live):
    seen = todo = 1 << start
    while todo:
        b = todo & -todo
        new = rows[b.bit_length() - 1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def certify(rows, matching, k, optimum):
    n = len(rows)
    full = (1 << n) - 1
    D = [sum(1 << v for v, c in enumerate(matching)
             if v != u and row & (1 << c)) for u, row in enumerate(rows)]
    T = transpose(D)
    pairs = [(r.bit_count(), c.bit_count()) for r, c in zip(D, T)]
    assert sum(p == (k, k) for p in pairs) == optimum

    deletions = [s for s in range(1 << n) if s.bit_count() < k]
    for s in deletions:
        live = full ^ s
        root = (live & -live).bit_length() - 1
        assert reach(D, root, live) == reach(T, root, live) == live

    # For every arc u->v find S avoiding both endpoints with v unreachable
    # from u in (D - uv) - S. Store S as a vertex bitmask.
    witnesses = [[] for _ in D]
    for u, row in enumerate(D):
        for v in bits(row):
            D[u] = row ^ (1 << v)
            endpoints = (1 << u) | (1 << v)
            s = next((s for s in deletions if not s & endpoints
                      and not reach(D, u, full ^ s) & (1 << v)), None)
            assert s is not None, (u, v)
            witnesses[u].append(s)
            D[u] = row
    return D, pairs, len(deletions), witnesses

for k, n in [(3, 10), (4, 12)]:
    full = (1 << n) - 1
    required = [0] + [min(n, s.bit_count() + k) for s in range(1, full + 1)]
    upper = (1 << k) - 1
    control = [full ^ upper] * k + [upper | (1 << j) for j in range(k, n)]
    assert expands(control, required) and optimize(control, k)[:2] == (4, 4)

    optima, gains = [], []
    hall_tight = degree_bound_tight = total_certified_arcs = 0
    best = None
    for seed in range(32):
        rows = greedy(n, seed, required)
        assert expands(rows, required)
        for i, row in enumerate(rows):
            for j in bits(row):
                rows[i] = row ^ (1 << j)
                assert not expands(rows, required)
                rows[i] = row

        lo, hi, matching, hall = optimize(rows, k)
        D, pairs, checks, witnesses = certify(rows, matching, k, lo)
        optima.append(lo)
        gains.append(hi - lo)
        hall_tight += hall[0] == lo
        low_count = sum(r.bit_count() == k + 1 for r in rows + transpose(rows))
        degree_bound_tight += max(0, low_count - n) == lo
        total_certified_arcs += sum(map(len, witnesses))
        if best is None or lo < best[0]:
            best = (lo, seed, rows, matching, hall, D, pairs, checks, witnesses)

    print(f"(k,n)=({k},{n}); control optimum=4; seeds=0..31")
    print("minimum costs by seed:", optima)
    print("minimum cost histogram:", dict(sorted(Counter(optima).items())))
    print("max minus min cost histogram:", dict(sorted(Counter(gains).items())))
    print("Hall bound tight:", hall_tight, "/32; endpoint-count bound tight:",
          degree_bound_tight, "/32; individually certified arcs:", total_certified_arcs)
    lo, seed, rows, matching, hall, D, pairs, checks, witnesses = best
    print("best optimum and seed:", lo, seed)
    print("bipartite row masks:", rows, "matched column by row:", matching)
    print("Hall (deficit,row mask,zero-cost neighbor mask):", hall)
    print("contracted out-neighbor masks:", D)
    print("(outdegree,indegree) by vertex:", pairs)
    print("strong vertex-deletion checks per graph:", checks)
    print("separator masks by tail, in increasing head order:", witnesses)
```
