```python
from collections import Counter
from itertools import combinations
import random
import numpy as np
from scipy.optimize import linear_sum_assignment
from pysat.solvers import Minisat22
from pysat.card import ITotalizer

# Explore alternative greedy deletion orders exactly. For a greedy terminal
# graph H, every feasible checkpoint B containing H must equal H union M:
# an edge of B-H can be deleted without breaking expansion, so is forced.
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
    return full, sub, levels

def terminal(n, ctx, seed):
    full, sub, init = ctx
    levels = init.copy()
    rows, cols = [full] * n, [full] * n
    order = list(range(n*n))
    random.Random(seed).shuffle(order)
    for e in order:
        i, j = divmod(e, n)
        a = sub[full ^ cols[j]] << (1 << i)
        if a & levels[0]:
            continue
        rows[i] ^= 1 << j
        cols[j] ^= 1 << i
        for s in range(len(levels)-1):
            levels[s] |= levels[s+1] & a
    return tuple(rows)

def transpose(rows, n):
    return [sum(1 << i for i in range(n) if rows[i] & (1 << j)) for j in range(n)]

def audit(H, k, m, expected):
    n = len(H)
    full = (1 << n) - 1
    assert sorted(m) == list(range(n))
    B = tuple(r | (1 << j) for r, j in zip(H, m))
    out = [sum(1 << h for h in range(n) if h != i and B[i] & (1 << m[h]))
           for i in range(n)]
    inc = transpose(out, n)
    kk = [i for i in range(n) if out[i].bit_count() == inc[i].bit_count() == k]
    assert len(kk) == expected
    checked = 0
    for s in range(full + 1):
        if s.bit_count() >= k:
            continue
        live = full ^ s
        for adj in (out, inc):
            seen = live & -live
            front = seen
            while front:
                z = 0
                for a in bits(front):
                    z |= adj[a]
                front = z & live & ~seen
                seen |= front
            assert seen == live
        checked += 1
    N = [0] * (full + 1)
    cert = {}
    for u in range(1, full + 1):
        b = u & -u
        N[u] = N[u ^ b] | out[b.bit_length()-1]
        outside = N[u] & ~u
        if outside.bit_count() != k:
            continue
        for h in bits(outside):
            tails = inc[h] & u
            if tails.bit_count() == 1:
                i = tails.bit_length()-1
                cert.setdefault((i, h), (u, outside ^ (1 << h)))
    assert len(cert) == sum(r.bit_count() for r in out)
    for (i, h), (u, s) in cert.items():
        assert s.bit_count() == k-1 and not (s & u) and not ((s | u) & (1 << h))
        assert [(a, b) for a in bits(u) for b in bits(out[a] & ~(u | s))] == [(i, h)]
    return dict(B=B, M=m, out=out, kk=kk, deletion_sets=checked, certified_arcs=len(cert)), cert

def optimize(H, k):
    n = len(H)
    full = (1 << n) - 1
    cols = transpose(H, n)
    lowL = [r.bit_count() == k+1 for r in H]
    lowR = [c.bit_count() == k+1 for c in cols]
    costs = np.array([[int(lowL[i] and lowR[j]) if H[i] & (1 << j) else n+1
                       for j in range(n)] for i in range(n)])
    _, m0 = linear_sum_assignment(costs)
    m0 = tuple(map(int, m0))
    baseline = sum(int(costs[i, j]) for i, j in enumerate(m0))
    assert baseline <= n

    def p(i, j):
        return 1 + n*i + j

    cnf = []
    top = n*n
    for block in ([[p(i, j) for j in range(n)] for i in range(n)] +
                  [[p(i, j) for i in range(n)] for j in range(n)]):
        cnf.append(block)
        cnf.extend([[-a, -b] for a, b in combinations(block, 2)])
    survive = {(i, j): {p(i, j)} for i in range(n) for j in bits(H[i])}
    marked = set()
    N = [0] * (full + 1)
    for u in range(1, full + 1):
        b = u & -u
        N[u] = N[u ^ b] | H[b.bit_length()-1]
        size = u.bit_count()
        if size > n-k:
            continue
        slack = N[u].bit_count() - size - k
        assert slack >= 0
        if slack:
            continue
        for j in bits(N[u]):
            tails = cols[j] & u
            if tails.bit_count() != 1:
                continue
            i = tails.bit_length()-1
            clause = survive[i, j]
            marked.add((i, j))
            # For an unmatched ij, its tight witness survives in H union M
            # iff M has no edge in U x ((R-N_H(U)) union {j}).
            if size == 1:
                clause.update(p(i, h) for h in bits(H[i]))
            elif size == n-k:
                clause.update(p(a, j) for a in bits(cols[j]))
            else:
                W = (full ^ N[u]) | (1 << j)
                top += 1
                w = top
                clause.add(w)
                for a in bits(u):
                    for h in bits(W & ~H[a]):
                        cnf.append([-w, -p(a, h)])
    assert marked == set(survive)
    cnf.extend(sorted(c) for c in survive.values())

    # A matched nonedge of H raises both endpoint degrees. Only matched
    # original edges with two originally low endpoints contribute cost.
    penalties, low_edges = [], []
    for i in range(n):
        low = [p(i, j) for j in bits(H[i]) if lowL[i] and lowR[j]]
        if low:
            top += 1
            penalties.append(top)
            low_edges.extend(low)
            cnf.extend([[-e, top] for e in low])
            cnf.append([-top] + low)

    lo, hi, best = 0, baseline, m0
    if not baseline:
        return baseline, lo, hi, best
    with ITotalizer(lits=penalties, ubound=baseline, top_id=top) as tot:
        with Minisat22(bootstrap_with=cnf + tot.cnf.clauses) as solver:
            while lo < hi:
                t = 0 if lo == 0 else (lo+hi-1)//2
                solver.conf_budget(18000)
                assumptions = [-e for e in low_edges] if t == 0 else [-tot.rhs[t]]
                sat = solver.solve_limited(assumptions=assumptions)
                if sat is None:
                    break
                if not sat:
                    lo = t+1
                    continue
                true = {e for e in solver.get_model() if e > 0}
                m = tuple(next(j for j in range(n) if p(i, j) in true) for i in range(n))
                val = sum(e in true for e in low_edges)
                assert lo <= val <= t
                audit(H, k, m, val)
                hi, best = val, m
    return baseline, lo, hi, best

for k in (2, 3):
    overall = None
    for n in range(8, 13):
        ctx = setup(n, k)
        pool = []
        for r in range(192):
            seed = 96000000 + 100000*k + 1000*n + r
            H = terminal(n, ctx, seed)
            count = sum(x.bit_count() == k+1 for x in (*H, *transpose(H, n)))
            pool.append((count, seed, H))
        selected = {h: s for _, s, h in pool[:4] + sorted(pool)[:8]}
        if (k, n) == (3, 9):
            selected[(209,283,197,302,316,225,232,195,278)] = 51171490
        if (k, n) == (3, 10):
            selected[(410,86,285,165,283,612,960,616,674,609)] = 23361425
        hist, base_hist = Counter(), Counter()
        improved = 0
        for H, seed in selected.items():
            baseline, lo, hi, m = optimize(H, k)
            hist[lo, hi] += 1
            base_hist[baseline] += 1
            improved += hi < baseline
            key = (hi, hi-lo, n, -(baseline-hi), seed)
            if overall is None or key < overall[0]:
                overall = key, H, seed, baseline, lo, hi, m
            if hi == 0:
                data, cert = audit(H, k, m, 0)
                print("ZERO", k, n, seed, "terminal_H", H, data,
                      "arc_certificates_i_h_U_S",
                      [(i,h,u,s) for (i,h),(u,s) in sorted(cert.items())], flush=True)
                raise SystemExit
        print("FAMILIES", k, n, "cores", len(selected), "core_costs", sorted(base_hist.items()),
              "optimum_intervals_over_all_supergraphs", sorted(hist.items()),
              "strict_improvements", improved, flush=True)
    _, H, seed, baseline, lo, hi, m = overall
    data, _ = audit(H, k, m, hi)
    print("BEST", k, "terminal_H", H, "seed", seed, "terminal_cost", baseline,
          "family_optimum_interval", (lo, hi), data, flush=True)
```
