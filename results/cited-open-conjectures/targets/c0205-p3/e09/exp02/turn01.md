```python
import itertools
import random
import time
from collections import Counter

import numpy as np
from scipy.optimize import linear_sum_assignment


def initial_layers(n, k):
    # Bit U represents the row subset whose binary mask is U.
    by_size = [1]
    for i in range(n):
        shift = 1 << i
        by_size = [a | (b << shift) for a, b in
                   zip(by_size + [0], [0] + by_size)]
    # Size n-k is handled separately by the column degree test.
    # L[t] represents all tested U with |N(U)|-|U|-k <= t.
    layers = [0]
    for size in range(n - k - 1, 0, -1):
        layers.append(layers[-1] | by_size[size])
    return layers


def masks(a):
    return tuple(sum(1 << j for j in np.flatnonzero(row).tolist()) for row in a)


def trial(n, k, seed, initial):
    rng = random.Random(seed)
    order = list(itertools.product(range(n), repeat=2))
    rng.shuffle(order)
    I = np.arange(n)
    B = np.ones((n, n), dtype=bool)
    F = B.copy()
    dr = np.full(n, n)
    dc = dr.copy()
    M = I.copy()
    # Z[j] has a bit for every U with no incidence into column j.
    Z = [1] * n
    L = initial.copy()
    step = 0
    defect = n*n - n
    best = (defect, step, masks(B), tuple(M.tolist()), masks(F))

    for i, j in order:
        if not F[i, j]:
            continue
        B[i, j] = False
        dr[i] -= 1
        dc[j] -= 1
        allowed = B & ~((dr[:, None] == k+1) & (dc == k+1))
        if not allowed[I, M].all():
            _, test = linear_sum_assignment(np.where(allowed, 0, n+1))
            if not allowed[I, test].all():
                B[i, j] = True
                dr[i] += 1
                dc[j] += 1
                continue

        # Exactly these U lose one neighbor. The shift adds row i.
        affected = Z[j] << (1 << i)
        assert not (affected & L[0])
        fresh = affected & L[1]
        for t in range(len(L)-1):
            L[t] |= affected & L[t+1]
        Z[j] |= affected
        F[i, j] = False
        if dr[i] == k+1:
            F[i, :] = False
        if dc[j] == k+1:
            F[:, j] = False

        # Previously essential entries stay essential. In column j old
        # tight U can acquire a sole incidence; elsewhere only fresh U matter.
        for c in (range(n) if fresh else (j,)):
            tight = L[0] if c == j else fresh
            if tight:
                for r in np.flatnonzero(F[:, c]).tolist():
                    if tight & (Z[c] << (1 << r)):
                        F[r, c] = False

        _, M = linear_sum_assignment(np.where(allowed, ~F, n+1))
        assert allowed[I, M].all()
        defect = int(F.sum() - F[I, M].sum())
        step += 1
        if defect < best[0]:
            best = (defect, step, masks(B), tuple(M.tolist()), masks(F))
        if not defect:
            break
    return best, defect, step+1


def direct_check(n, k, best):
    defect, _, B, M, F = best
    out = [sum(1 << v for v in range(n) if u != v and B[u] >> M[v] & 1)
           for u in range(n)]
    inc = [sum(1 << u for u in range(n) if out[u] >> v & 1)
           for v in range(n)]
    assert all((out[v].bit_count(), inc[v].bit_count()) != (k, k)
               for v in range(n))
    allv = (1 << n)-1
    survivors = [allv ^ sum(1 << v for v in S) for t in range(k)
                 for S in itertools.combinations(range(n), t)]

    def reaches(adj, root, live, target):
        seen = todo = root
        while todo and seen & target != target:
            x = todo & -todo
            todo ^= x
            new = adj[x.bit_length()-1] & live & ~seen
            todo |= new
            seen |= new
        return seen & target == target

    for live in survivors:
        root = live & -live
        assert reaches(out, root, live, live) and reaches(inc, root, live, live)

    removable = []
    blockers = {}
    for u in range(n):
        for v in range(n):
            if not out[u] >> v & 1:
                continue
            x, y = 1 << u, 1 << v
            out[u] ^= y
            for live in survivors:
                if live & x and live & y and not reaches(out, x, live, y):
                    blockers[u, v] = allv ^ live
                    break
            else:
                removable.append((u, v))
            out[u] |= y
            assert ((u, v) not in blockers) == bool(F[u] >> M[v] & 1)
    assert len(removable) == defect
    print("direct: intact_S, critical_arcs, removable_arcs, joints =",
          len(survivors), len(blockers), len(removable), 0)
    print("removable contracted arcs:", removable)
    if not defect:
        print("blocker vertex masks by contracted arc:", blockers)


for n, k in [(16, 3), (18, 4)]:
    started = time.monotonic()
    initial = initial_layers(n, k)
    run_min, terminal = Counter(), Counter()
    best = None
    visits = 0
    for seed in range(256):
        b, end, count = trial(n, k, seed, initial)
        visits += count
        run_min[b[0]] += 1
        terminal[end] += 1
        if best is None or b[0] < best[0]:
            best, best_seed = b, seed
        if not best[0] or time.monotonic()-started > 105:
            break
    print("n,k =", n, k, "seeds = 0..", seed, "retained visits =", visits)
    print("per-seed minimum defect histogram:", sorted(run_min.items()))
    print("terminal defect histogram:", sorted(terminal.items()))
    print("best seed, defect, accepted deletions:", best_seed, *best[:2])
    print("B row masks:", best[2])
    print("M (column by row):", best[3])
    print("F row masks:", best[4], flush=True)
    direct_check(n, k, best)
    if not best[0]:
        break
```
