```python
from itertools import permutations, product
from functools import cache, lru_cache
from collections import Counter

def experiment(m):
    items = "abcdefg"[:m]
    bit = {x: 1 << k for k, x in enumerate(items)}
    full = (1 << m) - 1
    perms = ["".join(p) for p in permutations(items)]
    base = lambda r: "".join(x for x in r if x in "abcd")
    first = [r for r in perms if base(r) == "dbac"
             and "".join(x for x in r if x not in "abcd") == items[4:]]
    second = [r for r in perms if base(r) == "bcda"]
    assert len(first) * len(second) == {6: 450, 7: 7350}[m]

    @cache
    def swaps(r):
        return tuple(r[:j] + r[j+1] + r[j] + r[j+2:] for j in range(m-1))

    @cache
    def bits(r):
        return tuple(bit[x] for x in r)

    @lru_cache(maxsize=131072)
    def rr(a, b):
        ranks = bits(a), bits(b)
        available, bundle1 = full, 0
        for turn in range(m):
            for x in ranks[turn % 2]:
                if x & available:
                    available ^= x
                    if turn % 2 == 0:
                        bundle1 |= x
                    break
        return bundle1

    @cache
    def values(r, h):
        single = {r[-1]: 0}
        for j in reversed(range(m-1)):
            single[r[j]] = single[r[j+1]] + (h if r[j] not in "abcd" else 1)
        return tuple(sum(single[x] for x in items if mask & bit[x])
                     for mask in range(full+1))

    @cache
    def projection(r):
        return "".join(x for x in r if x in "bcd")

    def certificate(truth, hs, path):
        # Independent replay using item lists, not the search's bundle masks.
        def trace(s):
            remaining = set(items)
            picks = []
            for t in range(m):
                x = next(x for x in s[t % 2] if x in remaining)
                remaining.remove(x)
                picks.append(x)
            return "".join(picks)
        v = [{x: sum(h if z not in "abcd" else 1 for z in r[r.index(x):-1])
              for x in items} for r, h in zip(truth, hs)]
        assert path[0] == truth and path[-1] in path[:-1]
        print("CYCLE", m, "truth", truth, "H", hs, "singleton utilities", v,
              "repeated index", path.index(path[-1]))
        for s, t in zip(path, path[1:]):
            i, = [j for j in (0, 1) if s[j] != t[j]]
            options = (s[i],) + swaps(s[i])
            k = options.index(t[i])
            pay = []
            for r in options:
                trial = (s[0], r) if i else (r, s[1])
                pay.append(sum(v[i][x] for x in trace(trial)[i::2]))
            assert k and pay[k] == max(pay) and pay[k] > pay[0]
            print(s, "RR picks", trace(s), "mover", i+1, "swap position", k,
                  "payoffs [stay, swaps from left]", pay)
        print(path[-1], "RR picks", trace(path[-1]), flush=True)

    totals = Counter()
    projections = Counter()
    by_h = {hs: Counter() for hs in product((1, 4), repeat=2)}
    examples = {}

    for truth in product(first, second):
        for hs, stats in by_h.items():
            va, vb = (values(r, h) for r, h in zip(truth, hs))
            parent = {truth: None}
            graph, height, active, stack, cycle = {}, {}, set(), [], []

            def visit(s):
                a, b = s
                here = rr(a, b)
                edges = []
                for i, current in enumerate((a, b)):
                    opts = swaps(current)
                    if i == 0:
                        scores = [va[rr(x, b)] for x in opts]
                        stay = va[here]
                    else:
                        scores = [vb[full ^ rr(a, x)] for x in opts]
                        stay = vb[full ^ here]
                    best = max(scores)
                    if best > stay:
                        edges.extend((x, b) if i == 0 else (a, x)
                                     for x, u in zip(opts, scores) if u == best)
                graph[s] = edges
                active.add(s)
                stack.append(s)
                for t in edges:
                    if t in active:
                        cycle.extend(stack + [t])
                        return
                    if t not in graph:
                        parent[t] = s
                        visit(t)
                        if cycle:
                            return
                stack.pop()
                active.remove(s)
                height[s] = max((1 + height[t] for t in edges), default=0)

            visit(truth)
            if cycle:
                certificate(truth, hs, cycle)
                return True

            seen_proj = {projection(b) for a, b in graph}
            projections.update(seen_proj)
            for s in graph:
                p = projection(s[1])
                if p != "bcd" and p not in examples:
                    path = [s]
                    while parent[path[-1]] is not None:
                        path.append(parent[path[-1]])
                    examples[p] = (hs, path[::-1])

            # In reverse DFS finishing order, all predecessors precede a vertex.
            # Mark every descendant of every dcb vertex, allowing detours.
            after = set()
            flip = set()
            for s in reversed(height):
                if projection(s[1]) == "dcb" or s in after:
                    for t in graph[s]:
                        after.add(t)
                        before = s[0].index("b") < s[0].index("d")
                        later = t[0].index("b") < t[0].index("d")
                        if before != later:
                            flip.add("bd->db" if before else "db->bd")
            stats["cases"] += 1
            stats["nodes"] += len(graph)
            stats["edges"] += sum(map(len, graph.values()))
            stats["truth_terminal"] += not graph[truth]
            stats["max_moves"] = max(stats["max_moves"], height[truth])
            stats["reach_dcb"] += "dcb" in seen_proj
            stats["then_bd->db"] += "bd->db" in flip
            stats["then_db->bd"] += "db->bd" in flip

    print("m =", m, "ranking pairs =", len(first)*len(second), "cycles = 0")
    for hs, stats in by_h.items():
        print("H1,H2", hs, dict(stats))
    print("cases reaching each agent-2 projection:", dict(sorted(projections.items())))
    for p, ex in sorted(examples.items()):
        print("first path to", p, "(H1,H2), full profiles:", ex)
    print(flush=True)
    return False

for m in (6, 7):
    if experiment(m):
        break
```
