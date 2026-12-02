```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import exp, log1p
from random import Random
from time import monotonic

import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Minisat22


def interval_dp(g, w):
    block = [i for i, size in enumerate(w) for _ in range(size)]
    n = len(block)
    left = [bytearray(n) for _ in block]
    right = [bytearray(n) for _ in block]
    col = [1] * n
    best, ties = 1, 0
    for i in reversed(range(n)):
        row = 1
        mask = g[block[i]]
        a, b = left[i], right[i]
        for j in range(i + 1, n):
            if not (mask >> block[j]) & 1:
                x, y = col[j] + 1, row + 1
                a[j], b[j] = x, y
                if y > col[j]:
                    col[j] = y
                if x > row:
                    row = x
                if x > best:
                    best, ties = x, 1
                elif x == best:
                    ties += 1
    return best, ties, block, left, right


def independent_check(g, w):
    block = [i for i, size in enumerate(w) for _ in range(size)]
    n = len(block)

    def blue(i, j):
        return not ((g[block[i]] >> block[j]) & 1)

    @lru_cache(None)
    def extra(i, j, move_left):
        if move_left:
            return max((1 + extra(t, j, False)
                        for t in range(i + 1, j) if blue(t, j)), default=0)
        return max((1 + extra(i, t, True)
                    for t in range(i + 1, j) if blue(i, t)), default=0)

    maximum = max((2 + extra(i, j, True)
                   for i, j in combinations(range(n), 2) if blue(i, j)), default=1)
    triangles = sum(1 for i, j, k in combinations(range(len(w)), 3)
                    if g[i] >> j & g[i] >> k & g[j] >> k & 1)
    return triangles, maximum


def search(b, n, ell, seconds):
    rng = Random(413000 + b)
    start = monotonic()
    pairs = list(combinations(range(b), 2))
    pool = IDPool()
    edge = {(i, j): pool.id(('red', i, j)) for i, j in pairs}
    ge = {(i, h): pool.id(('size>=', i, h)) for i in range(b) for h in range(2, 8)}
    cnf = []
    for i, j, k in combinations(range(b), 3):
        cnf.append([-edge[i, j], -edge[i, k], -edge[j, k]])
    for i in range(b):
        for h in range(3, 8):
            cnf.append([-ge[i, h], ge[i, h - 1]])
    cnf.extend(CardEnc.equals(list(ge.values()), n - b, vpool=pool,
                              encoding=EncType.totalizer).clauses)

    # Every red neighbourhood expands to a blue clique.
    for i in range(b):
        neighbours = []
        for j in range(b):
            if j == i:
                continue
            e = edge[min(i, j), max(i, j)]
            neighbours.append(e)
            for h in range(2, 8):
                z = pool.id(('neighbour-unit', i, j, h))
                cnf.append([-e, -ge[j, h], z])
                neighbours.append(z)
        cnf.extend(CardEnc.atmost(neighbours, ell - 1, vpool=pool,
                                  encoding=EncType.totalizer).clauses)

    sat = Minisat22(bootstrap_with=cnf)
    seen = set()
    counts = Counter()
    best = None

    def red_pairs(g):
        return [(i + 1, j + 1) for i, j in pairs if g[i] >> j & 1]

    def record(g, w, dp, source):
        nonlocal best
        m, ties = dp[:2]
        counts[source] += 1
        if best is None or (m, ties) < best[:2]:
            if best is None or m < best[0]:
                print("improvement", (b, n, ell), source, "maximum", m,
                      "elapsed", round(monotonic() - start, 1), flush=True)
            best = (m, ties, g[:], w[:])
        if m < ell:
            check = independent_check(g, w)
            assert check == (0, m) and len(w) == b and sum(w) == n and min(w) >= 1 and max(w) <= 7
            print("COUNTEREXAMPLE", (b, n, ell), "sizes", w, "red_pairs_1_based",
                  red_pairs(g), "independent_check", check, flush=True)
            return True
        return False

    def cut_paths(g, w, dp, number):
        _, _, block, left, right = dp
        starts = [(i, j) for i in range(n) for j in range(i + ell - 1, n)
                  if left[i][j] >= ell]
        assert starts
        last_pairs = []
        for rep in range(number):
            i, j = rng.choice(starts)
            path = [i, j]
            mode = rng.randrange(4)
            for rem in range(ell - 1, 1, -1):
                move_left = len(path) % 2 == 0
                choices = ([t for t in range(i + 1, j) if right[t][j] >= rem]
                           if move_left else
                           [t for t in range(i + 1, j) if left[i][t] >= rem])
                if mode == 0:
                    t = choices[0] if move_left else choices[-1]
                elif mode == 1:
                    t = choices[-1] if move_left else choices[0]
                else:
                    same = ([t for t in choices if block[t] == block[i if move_left else j]]
                            if mode == 2 else [])
                    t = rng.choice(same or choices)
                if move_left:
                    i = t
                else:
                    j = t
                path.append(t)
            assert len(path) == ell
            bp = [block[t] for t in path]
            used = Counter(bp)
            last_pairs = sorted({(min(x, y), max(x, y))
                                 for x, y in zip(bp, bp[1:]) if x != y})
            assert all(not (g[x] >> y & 1) for x, y in last_pairs)
            clause = tuple(sorted([edge[p] for p in last_pairs] +
                                  [-ge[i, h] for i, h in used.items() if h >= 2]))
            if clause not in seen:
                seen.add(clause)
                sat.add_clause(clause)
        return last_pairs

    def saturate(g):
        order = pairs[:]
        rng.shuffle(order)
        for i, j in order:
            if not (g[i] & g[j]):
                g[i] |= 1 << j
                g[j] |= 1 << i
        return g

    def seed(kind):
        w = [4] * b
        if kind == 0:
            s = b // 2
            f = lambda i, j: (i < s) != (j < s)
            if b % 2:
                w[0] += 1
                w[1] += 1
                w[-1] -= 1
                w[-2] -= 1
            else:
                w[0], w[1] = 3, 5
        elif kind == 1:
            ch = nx.chvatal_graph()
            p = list(range(b))
            rng.shuffle(p)
            f = lambda i, j: ch.has_edge(p[i] % 12, p[j] % 12)
        elif kind == 2:
            q = 3 * ((b + 1) // 3) - 1
            p = list(range(b))
            rng.shuffle(p)
            f = lambda i, j: ((p[i] - p[j]) % q) % 3 == 1
        else:
            f = lambda i, j: False
        g = [0] * b
        for i, j in pairs:
            if f(i, j):
                g[i] |= 1 << j
                g[j] |= 1 << i
        return saturate(g), w

    def propose(g, w, witness_pairs):
        g, w = g[:], w[:]
        r = rng.random()
        if r < .48:
            i = rng.choice([i for i in range(b) if w[i] > 1])
            j = rng.choice([j for j in range(b) if w[j] < 7 and j != i])
            d = rng.randint(1, min(2, w[i] - 1, 7 - w[j]))
            w[i] -= d
            w[j] += d
        elif r < .68:
            p = list(range(b))
            i, j = rng.sample(p, 2)
            if rng.randrange(2):
                p[i], p[j] = p[j], p[i]
            else:
                p.insert(j, p.pop(i))
            w = [w[x] for x in p]
            g = [sum(1 << t for t, y in enumerate(p) if g[x] >> y & 1) for x in p]
        else:
            opts = witness_pairs or [(i, j) for i, j in pairs if not (g[i] >> j & 1)]
            i, j = rng.choice(opts)
            common = g[i] & g[j]
            for t in range(b):
                if common >> t & 1:
                    x = rng.choice((i, j))
                    g[x] &= ~(1 << t)
                    g[t] &= ~(1 << x)
            g[i] |= 1 << j
            g[j] |= 1 << i
            saturate(g)
        return g, w

    status = "budget reached"
    try:
        # Seed the unrestricted SAT search with cuts from exact, targeted local moves.
        step = 0
        while monotonic() - start < .34 * seconds:
            phase = step % 350
            if phase == 0:
                cycle = step // 350
                if cycle > 3 and cycle % 2 == 0:
                    g, w = best[2][::], best[3][::]
                else:
                    g, w = seed(cycle % 4)
                score, witness_pairs = float("inf"), []
                ng, nw = g, w
            else:
                ng, nw = propose(g, w, witness_pairs)
            dp = interval_dp(ng, nw)
            if record(ng, nw, dp, "local"):
                return True
            used_pairs = cut_paths(ng, nw, dp, 1)
            ns = dp[0] + .12 * log1p(dp[1])
            temp = .15 + 1.15 * (1 - phase / 350) ** 2
            if ns <= score or rng.random() < exp((score - ns) / temp):
                g, w, score, witness_pairs = ng, nw, ns, used_pairs
            step += 1

        # No template, ordering, or weight pattern is fixed in the SAT model.
        sat.set_phases([edge[i, j] if best[2][i] >> j & 1 else -edge[i, j]
                        for i, j in pairs] +
                       [v if best[3][i] >= h else -v for (i, h), v in ge.items()])
        while monotonic() - start < seconds:
            sat.conf_budget(300)
            ans = sat.solve_limited()
            if ans is None:
                counts["conflict_budget_interruptions"] += 1
                continue
            if not ans:
                status = "solver UNSAT (no independently checked proof)"
                break
            positive = {x for x in sat.get_model() if x > 0}
            w = [1 + sum(ge[i, h] in positive for h in range(2, 8)) for i in range(b)]
            g = [0] * b
            for i, j in pairs:
                if edge[i, j] in positive:
                    g[i] |= 1 << j
                    g[j] |= 1 << i
            saturate(g)  # Only adds red pairs while preserving triangle-freeness.
            dp = interval_dp(g, w)
            if record(g, w, dp, "joint_SAT"):
                return True
            before = len(seen)
            cut_paths(g, w, dp, 48)
            assert len(seen) > before
        m, ties, g, w = best
        check = independent_check(g, w)
        assert check == (0, m)
        print("RESULT", (b, n, ell), status, dict(counts), "distinct_path_cuts", len(seen),
              "best_sizes", w, "red_pairs_1_based", red_pairs(g),
              "independent_check_(block_triangles,max_blue_AP)", check, flush=True)
        return False
    finally:
        sat.delete()


if not search(12, 48, 20, 125):
    search(17, 68, 28, 125)
```
