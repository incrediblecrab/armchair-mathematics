```python
from collections import defaultdict
from fractions import Fraction
from functools import cache, lru_cache
from itertools import permutations
from math import factorial, gcd, lcm


def rational_point(rows, n):
    """Exact Fourier-Motzkin elimination; each row means a*x >= b."""
    tight = {}
    for row in rows:
        a, b = row[:-1], row[-1]
        if not any(a):
            if b > 0:
                return None
            continue
        d = gcd(*row)
        a, b = tuple(x // d for x in a), b // d
        tight[a] = max(b, tight.get(a, b))
    if n == 0:
        return ()
    rows = [a + (b,) for a, b in tight.items()]
    j = min(range(n), key=lambda k:
            sum(r[k] > 0 for r in rows) * sum(r[k] < 0 for r in rows))
    pos = [r for r in rows if r[j] > 0]
    neg = [r for r in rows if r[j] < 0]

    def omit(r):
        return r[:j] + r[j+1:]

    projected = {omit(r) for r in rows if r[j] == 0}
    for p in pos:
        for q in neg:
            projected.add(tuple(p[j]*y - q[j]*x for x, y in zip(omit(p), omit(q))))
    z = rational_point(projected, n-1)
    if z is None:
        return None

    def bound(r):
        return (Fraction(r[-1]) - sum(a*x for a, x in zip(omit(r)[:-1], z))) / r[j]

    lo = max(map(bound, pos), default=None)
    hi = min(map(bound, neg), default=None)
    assert lo is None or hi is None or lo <= hi
    x = lo if lo is not None else hi if hi is not None else Fraction(0)
    out = z[:j] + (x,) + z[j:]
    assert all(sum(a*x for a, x in zip(r[:-1], out)) >= r[-1] for r in rows)
    return out


def run(m):
    items = tuple(range(m))
    full = (1 << m) - 1

    @lru_cache(maxsize=32768)
    def rr_first(s):
        left, first = full, 0
        for turn in range(m):
            g = next(g for g in s[turn % 2] if left & (1 << g))
            left ^= 1 << g
            if turn % 2 == 0:
                first |= 1 << g
        return first

    def bundle(s, i):
        return rr_first(s) ^ (full if i else 0)

    @cache
    def swaps(r):
        return tuple(r[:k] + (r[k+1], r[k]) + r[k+2:] for k in range(m-1))

    def menu(s, i):
        a, b = s
        return (s,) + (tuple((a, r) for r in swaps(b)) if i
                       else tuple((r, b) for r in swaps(a)))

    @cache
    def ranks(order, mask):
        return tuple(k for k, g in enumerate(order) if mask & (1 << g))

    @cache
    def dominates(a, b):
        assert len(a) == len(b)
        return a != b and all(x <= y for x, y in zip(a, b))

    def edges(s, truth):
        for i in range(2):
            opts = menu(s, i)
            v = [ranks(truth[i], bundle(t, i)) for t in opts]
            distinct = set(v)
            keep = {b for b in distinct if b != v[0]
                    and not any(dominates(a, b) for a in distinct)}
            for k in range(1, m):
                if v[k] in keep:
                    yield opts[k], i, k

    @cache
    def gap_coeffs(rank_tuple):
        return tuple(sum(r <= k for r in rank_tuple) for k in range(m-1))

    base = frozenset(tuple(int(k == j) for k in range(m-1)) + (1,)
                     for j in range(m-1))

    @lru_cache(maxsize=4096)
    def solve(rows):
        return rational_point(rows, m-1)

    def test_paths(truth, graph, core):
        @cache
        def constraints(s, i, k):
            v = [gap_coeffs(ranks(truth[i], bundle(t, i))) for t in menu(s, i)]
            rows = set()
            for j, other in enumerate(v):
                a = tuple(x-y for x, y in zip(v[k], other))
                b = int(j == 0)  # strict gain over staying; weak against swaps
                if min(a) < 0 or sum(a) < b:  # otherwise implied by gaps >= 1
                    rows.add(a + (b,))
            return frozenset(rows)

        path, active = [], {truth: 0}

        def dfs(s, systems):
            for t, i, k in graph[s]:
                if t not in core:
                    continue
                new = list(systems)
                new[i] = systems[i] | constraints(s, i, k)
                if solve(new[i]) is None:
                    continue
                path.append((s, i, k))
                if t in active:
                    return path.copy(), active[t], tuple(solve(rows) for rows in new)
                active[t] = len(path)
                result = dfs(t, new)
                if result is not None:
                    return result
                del active[t]
                path.pop()
            return None

        return dfs(truth, (base, base))

    def emit(truth, result):
        path, repeat, gaps = result
        show = lambda s: tuple(tuple(g+1 for g in order) for order in s)
        utilities = []
        for order, d in zip(truth, gaps):
            scale = lcm(*(x.denominator for x in d))
            d = tuple(int(scale*x) for x in d)
            assert all(x >= 1 for x in d)
            utilities.append(tuple(sum(d[order.index(g):]) for g in items))
        print("CERTIFICATE: labels, movers and swap positions are one-based")
        print("truth", show(truth), "utilities in item-label order", utilities)
        for j, (s, i, k) in enumerate(path):
            opts = menu(s, i)
            pay = []
            for t in opts:  # independent RR replay using sets of remaining labels
                left, value = set(items), 0
                for turn in range(m):
                    p = turn % 2
                    g = next(g for g in t[p] if g in left)
                    left.remove(g)
                    if p == i:
                        value += utilities[i][g]
                pay.append(value)
            assert pay[k] == max(pay) and pay[k] > pay[0]
            assert opts[k] == path[j+1 if j+1 < len(path) else repeat][0]
            print("time", j, "profile", show(s), "mover", i+1, "swap", k,
                  "payoffs [stay, swaps from left to right]", pay)
        print("time", len(path), "= time", repeat, "profile", show(path[repeat][0]))

    orders = vertices = edge_count = cyclic = 0
    longest_dag = 0
    found = False
    for order in permutations(items):
        truth = (items, order)
        graph, todo = {}, [truth]
        while todo:
            s = todo.pop()
            if s not in graph:
                graph[s] = list(edges(s, truth))
                todo.extend(t for t, _, _ in graph[s] if t not in graph)

        pred = defaultdict(list)
        remaining = {s: len(es) for s, es in graph.items()}
        for s, es in graph.items():
            for t, _, _ in es:
                pred[t].append(s)
        orders += 1
        vertices += len(graph)
        edge_count += sum(remaining.values())

        # Remove sinks. The residual is exactly the states that can reach a cycle.
        sinks = [s for s, d in remaining.items() if d == 0]
        height = dict.fromkeys(graph, 0)
        while sinks:
            t = sinks.pop()
            for s in pred[t]:
                height[s] = max(height[s], 1 + height[t])
                remaining[s] -= 1
                if remaining[s] == 0:
                    sinks.append(s)
        core = {s for s, d in remaining.items() if d}
        if core:
            cyclic += 1
            assert truth in core
            if not found:
                result = test_paths(truth, graph, core)
                if result is not None:
                    emit(truth, result)
                    found = True
        else:
            assert all(height[s] > height[t] for s, es in graph.items() for t, _, _ in es)
            longest_dag = max(longest_dag, height[truth])

    assert orders == factorial(m)
    print(dict(m=m, relative_orders=orders, total_reachable_vertices=vertices,
               total_retained_edges=edge_count, orders_with_pruned_cycle=cyclic,
               longest_path_among_acyclic_graphs=longest_dag,
               fixed_utility_counterexample=found), flush=True)


for m in (6, 7):
    run(m)
```
