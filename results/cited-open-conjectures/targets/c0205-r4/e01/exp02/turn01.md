```python
from collections import Counter, deque
from functools import lru_cache
import random
import numpy as np
from scipy.optimize import linear_sum_assignment

RUNS = 1024
BASE = 20261202

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def setup(n, k):
    full = (1 << n) - 1
    # Bit U of sub[T] says U is a subset of T.
    sub = [1] * (full + 1)
    levels = [0] * (n - k)
    for u in range(1, full + 1):
        b = u & -u
        z = sub[u ^ b]
        sub[u] = z | (z << b)
        slack = n - k - u.bit_count()
        if slack >= 0:
            levels[slack] |= 1 << u
    for s in range(1, len(levels)):
        levels[s] |= levels[s - 1]
    table = (np.arange(full + 1)[:, None] & (1 << np.arange(n))) != 0
    return full, sub, levels, table

def greedy(n, k, ctx, seed):
    full, sub, initial, _ = ctx
    levels = initial.copy()
    rows, cols = [full] * n, [full] * n
    order = list(range(n * n))
    random.Random(seed).shuffle(order)
    trail = deque(maxlen=n + 1)
    trail.append((tuple(rows), tuple(cols), levels[0]))
    for edge in order:
        i, j = divmod(edge, n)
        if min(rows[i].bit_count(), cols[j].bit_count()) == k + 1:
            continue
        # Exactly the U for which (i,j) is the sole edge from U to j.
        affected = sub[full ^ cols[j]] << (1 << i)
        if affected & levels[0]:
            continue
        rows[i] ^= 1 << j
        cols[j] ^= 1 << i
        # levels[s] contains eligible U of slack <= s. Affected slacks drop by one.
        for s in range(len(levels) - 1):
            levels[s] |= affected & levels[s + 1]
        trail.append((tuple(rows), tuple(cols), levels[0]))
    return reversed(trail)

def forced_assignment(n, k, ctx, rows, cols, tight):
    full, sub, _, table = ctx
    forced = [0] * n
    used = 0
    for j in range(n):
        base = sub[full ^ cols[j]]
        for i in bits(cols[j]):
            if not ((base << (1 << i)) & tight):
                if forced[i] or (used >> j) & 1:
                    return "conflict", None
                forced[i] = 1 << j
                used |= 1 << j
    allowed = [forced[i] or (rows[i] & ~used) for i in range(n)]
    lo = np.array([r.bit_count() == k + 1 for r in rows])
    li = np.array([c.bit_count() == k + 1 for c in cols])
    cost = np.where(table[allowed], lo[:, None] & li, n + 1)
    a, m = linear_sum_assignment(cost)
    value = int(cost[a, m].sum())
    if value > n:
        return "no_extension", None
    lb = max(0, int(lo.sum() + li.sum()) - n)
    return "feasible", (value, tuple(map(int, m)), used.bit_count(), lb)

def direct_audit(n, k, rows, m, expected, tracked_tight=None):
    full = (1 << n) - 1
    cols = [sum(1 << i for i in range(n) if (rows[i] >> j) & 1) for j in range(n)]
    assert sorted(m) == list(range(n)) and all((rows[i] >> m[i]) & 1 for i in range(n))
    low = [[int(rows[i].bit_count() == cols[j].bit_count() == k + 1)
            for j in range(n)] for i in range(n)]
    # Independently enumerate neighborhoods and mark unique-crossing edges.
    N = [0] * (full + 1)
    witnesses, tight = {}, 0
    for u in range(1, full + 1):
        b = u & -u
        N[u] = N[u ^ b] | rows[b.bit_length() - 1]
        if u.bit_count() > n - k:
            continue
        slack = N[u].bit_count() - u.bit_count() - k
        assert slack >= 0
        if not slack:
            tight |= 1 << u
            for j in bits(N[u]):
                tails = u & cols[j]
                if tails.bit_count() == 1:
                    witnesses.setdefault((tails.bit_length() - 1, j), u)
    if tracked_tight is not None:
        assert tight == tracked_tight
    forced = [(i, j) for i in range(n) for j in bits(rows[i]) if (i, j) not in witnesses]
    assert all(m[i] == j for i, j in forced)
    fixed = dict(forced)

    @lru_cache(None)
    def opt(used):
        i = used.bit_count()
        if i == n:
            return 0
        choices = (1 << fixed[i] if i in fixed else rows[i]) & ~used
        return min((low[i][j] + opt(used | (1 << j)) for j in bits(choices)), default=n + 1)

    assert opt(0) == expected == sum(low[i][m[i]] for i in range(n))
    inv = {j: i for i, j in enumerate(m)}
    def paired(right):
        return sum(1 << inv[j] for j in bits(right))
    out = [paired(row) ^ (1 << i) for i, row in enumerate(rows)]
    inc = [sum(1 << i for i in range(n) if (out[i] >> h) & 1) for h in range(n)]
    connectivity_checks = 0
    for s in range(full + 1):
        if s.bit_count() >= k:
            continue
        live = full ^ s
        for adj in (out, inc):
            seen = live & -live
            frontier = seen
            while frontier:
                nxt = 0
                for i in bits(frontier):
                    nxt |= adj[i]
                frontier = nxt & live & ~seen
                seen |= frontier
            assert seen == live
        connectivity_checks += 1
    cert = []
    for i in range(n):
        for h in bits(out[i]):
            u = witnesses[i, m[h]]
            s = paired(N[u]) & ~u & ~(1 << h)
            assert s.bit_count() == k - 1 and not ((u | s) >> h) & 1
            crossing = [(a, b) for a in bits(u) for b in bits(out[a] & ~(u | s))]
            assert crossing == [(i, h)]
            cert.append((i, h, u, s))
    return tight.bit_count(), len(forced), connectivity_checks, cert

for k in (2, 3):
    for n in range(8, 13):
        ctx = setup(n, k)
        if k == 2:
            rim = n - 1
            wheel = [(1 << i) | (1 << ((i + 1) % rim)) | (1 << rim) for i in range(rim)]
            wheel.append((1 << rim) - 1)
            wheel_m = tuple([rim] + list(range(1, rim)) + [0])
            direct_audit(n, 2, wheel, wheel_m, rim - 1)

        hist, statuses = Counter(), Counter()
        improved = lb_zero = 0
        best_key, best_data = None, None
        for run in range(RUNS):
            seed = BASE + 1_000_000 * k + 10_000 * n + run
            runbest = n + 1
            for back, (rows, cols, tight) in enumerate(greedy(n, k, ctx, seed)):
                status, result = forced_assignment(n, k, ctx, rows, cols, tight)
                statuses[status] += 1
                if status == "conflict":
                    # Rolling back only enlarges the set of unmarked edges.
                    break
                if status != "feasible":
                    continue
                val, m, nf, lb = result
                if back == 0:
                    assert nf == 0
                    terminal = val
                runbest = min(runbest, val)
                lb_zero += int(lb == 0)
                key = (val, lb, -nf)
                if best_key is None or key < best_key:
                    best_key, best_data = key, (seed, back, rows, m, tight)
                if val == 0:
                    audit = direct_audit(n, k, rows, m, val, tight)
                    print("ZERO", dict(k=k, n=n, seed=seed, back=back, rows=rows, M=m,
                          vertex_deletion_sets=audit[2], arc_certificates_i_h_U_S=audit[3]), flush=True)
                    raise SystemExit
            assert runbest <= n
            hist[runbest] += 1
            improved += int(runbest < terminal)
        seed, back, rows, m, tight = best_data
        nt, nf, ns, cert = direct_audit(n, k, rows, m, best_key[0], tight)
        print(dict(k=k, n=n, runs=RUNS, best_cost_per_run=dict(sorted(hist.items())),
                   inspected=dict(statuses), improved_over_terminal=improved,
                   feasible_with_counting_bound_zero=lb_zero,
                   best=dict(seed=seed, deletions_rolled_back=back, rows=rows, M=m,
                             cost=best_key[0], counting_bound=best_key[1], forced=nf,
                             tight_sets=nt, vertex_deletion_sets=ns, certified_arcs=len(cert))),
              flush=True)
```
