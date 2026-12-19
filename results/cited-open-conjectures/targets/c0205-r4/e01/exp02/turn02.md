```python
from collections import Counter
from functools import lru_cache
import random
import numpy as np
from scipy.optimize import linear_sum_assignment

RUNS = 512
BASE = 20261202

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def setup(n, k):
    full = (1 << n) - 1
    sub = [1] * (full + 1)
    levels = [0] * (n - k)
    for u in range(1, full + 1):
        b = u & -u
        z = sub[u ^ b]
        sub[u] = z | (z << b)
        s = n - k - u.bit_count()
        if s >= 0:
            levels[s] |= 1 << u
    for s in range(1, len(levels)):
        levels[s] |= levels[s - 1]
    table = (np.arange(full + 1)[:, None] & (1 << np.arange(n))) != 0
    return full, sub, levels, table

def sample(n, k, ctx, seed, mode):
    full, sub, init, table = ctx
    levels = init.copy()
    rows, cols = [full] * n, [full] * n
    rd, cd = [n] * n, [n] * n
    rng = random.Random(seed)
    P = set(rng.sample(range(n), n // 2))
    order = [(i, j) for i in range(n) for j in range(n) if i != j]
    rng.shuffle(order)
    if mode == "polar":
        # First shed edges with two intended low endpoints.
        order.sort(key=lambda e: not (e[0] in P and e[1] not in P))
    elif mode == "polar_local":
        # Favor interval neighborhoods, hence more nonsingleton tight cuts.
        order.sort(key=lambda e: ((e[1] - e[0]) % n
                   + (n / 2 if e[0] in P and e[1] not in P else 0)
                   + rng.random() * n / 2), reverse=True)

    def sweep(order, floors):
        for i, j in order:
            if not ((rows[i] >> j) & 1):
                continue
            if (rd[i] <= k + 1 + (floors and i not in P) or
                cd[j] <= k + 1 + (floors and j in P)):
                continue
            affected = sub[full ^ cols[j]] << (1 << i)
            if levels[0] & affected:
                continue
            rows[i] ^= 1 << j
            cols[j] ^= 1 << i
            rd[i] -= 1
            cd[j] -= 1
            for s in range(len(levels) - 1):
                levels[s] |= levels[s + 1] & affected

    if mode != "uniform":
        sweep(order, True)
        rng.shuffle(order)
    sweep(order, False)
    # Keeping the identity to this checkpoint guarantees at least one
    # extension. Optimize over ALL matchings, not just the identity.
    tight = levels[0]
    fixed = 0
    for j in range(n):
        base = sub[full ^ cols[j]]
        for i in bits(cols[j]):
            if not (tight & (base << (1 << i))):
                assert i == j
                fixed |= 1 << i
    allowed = [(1 << i) if fixed & (1 << i) else rows[i] & ~fixed for i in range(n)]
    lo = np.array([d == k + 1 for d in rd])
    li = np.array([d == k + 1 for d in cd])
    assert not any(lo[i] or li[i] for i in bits(fixed))
    cost = np.where(table[allowed], lo[:, None] & li, n + 1)
    a, m = linear_sum_assignment(cost)
    optimum = int(cost[a, m].sum())
    identity = int((lo & li).sum())
    plain = max(0, int(lo.sum() + li.sum()) - n)
    forced_bound = max(0, int(lo.sum() + li.sum()) + fixed.bit_count() - n)
    assert plain <= forced_bound <= optimum <= identity
    return optimum, identity, plain, forced_bound, fixed, tuple(rows), tuple(map(int, m)), tight

def audit(n, k, result):
    optimum, identity, plain, bound, fixed, rows, m, tracked = result
    full = (1 << n) - 1
    cols = [sum(1 << i for i in range(n) if rows[i] & (1 << j)) for j in range(n)]
    N = [0] * (full + 1)
    witnesses, tight = {}, 0
    for u in range(1, full + 1):
        b = u & -u
        N[u] = N[u ^ b] | rows[b.bit_length() - 1]
        if u.bit_count() > n - k:
            continue
        slack = N[u].bit_count() - u.bit_count() - k
        assert slack >= 0
        if slack == 0:
            tight |= 1 << u
            for j in bits(N[u]):
                tails = u & cols[j]
                if tails.bit_count() == 1:
                    witnesses.setdefault((tails.bit_length() - 1, j), u)
    assert tracked == tight
    assert {(i, j) for i in range(n) for j in bits(rows[i]) if (i, j) not in witnesses
           } == {(i, i) for i in bits(fixed)}
    @lru_cache(None)
    def dp(used):
        i = used.bit_count()
        if i == n:
            return 0
        opts = ((1 << i) if (fixed >> i) & 1 else rows[i]) & ~used
        return min((int(rows[i].bit_count() == cols[j].bit_count() == k + 1)
                    + dp(used | (1 << j)) for j in bits(opts)), default=n + 1)
    assert dp(0) == optimum
    assert sorted(m) == list(range(n)) and all((rows[i] >> m[i]) & 1 for i in range(n))
    inv = {j: i for i, j in enumerate(m)}
    def paired(x):
        return sum(1 << inv[j] for j in bits(x))
    out = [paired(row) ^ (1 << i) for i, row in enumerate(rows)]
    inc = [sum(1 << i for i in range(n) if (out[i] >> h) & 1) for h in range(n)]
    kk = [i for i in range(n) if out[i].bit_count() == inc[i].bit_count() == k]
    assert len(kk) == optimum
    checks = 0
    for s in range(full + 1):
        if s.bit_count() >= k:
            continue
        live = full ^ s
        for adj in (out, inc):
            seen = live & -live
            frontier = seen
            while frontier:
                z = 0
                for i in bits(frontier):
                    z |= adj[i]
                frontier = z & live & ~seen
                seen |= frontier
            assert seen == live
        checks += 1
    cert = []
    for i in range(n):
        for h in bits(out[i]):
            u = witnesses[i, m[h]]
            s = paired(N[u]) & ~u & ~(1 << h)
            assert s.bit_count() == k - 1 and not ((u | s) & (1 << h))
            assert [(a, b) for a in bits(u) for b in bits(out[a] & ~(u | s))] == [(i, h)]
            cert.append((i, h, u, s))
    return dict(kk=kk, tight_sets=tight.bit_count(), deletion_sets=checks,
                certified_arcs=len(cert)), cert

for k in (2, 3):
    best = None
    for n in range(8, 13):
        ctx = setup(n, k)
        for t, mode in enumerate(("uniform", "polar", "polar_local")):
            hist = Counter()
            improved = gain = plain_zero = forced_zero = 0
            for run in range(RUNS):
                seed = BASE + 10_000_000 * k + 100_000 * n + 10_000 * t + run
                res = sample(n, k, ctx, seed, mode)
                val, original, lb, fb, fixed, rows, m, tight = res
                hist[val] += 1
                improved += original > val
                gain += original - val
                plain_zero += lb == 0
                forced_zero += fb == 0
                key = (val, fb, lb, -(original - val), n, seed)
                if best is None or key < best[0]:
                    best = (key, n, seed, mode, res)
                if val == 0:
                    details, cert = audit(n, k, res)
                    print("ZERO", k, n, seed, mode, "rows", rows, "M", m, details,
                          "arc_certificates_i_h_U_S", cert, flush=True)
                    raise SystemExit
            print(k, n, mode, "cost_hist", sorted(hist.items()), "rematch_improved", improved,
                  "total_gain", gain, "plain_bound_zero", plain_zero,
                  "forced_bound_zero", forced_zero, flush=True)
    _, n, seed, mode, res = best
    val, original, lb, fb, fixed, rows, m, _ = res
    details, _ = audit(n, k, res)
    print("BEST", dict(k=k, n=n, mode=mode, seed=seed, rows=rows, M=m,
          identity_cost=original, minimum=val, plain_bound=lb, forced_bound=fb,
          forced_diagonal_indices=list(bits(fixed)), **details), flush=True)
```
