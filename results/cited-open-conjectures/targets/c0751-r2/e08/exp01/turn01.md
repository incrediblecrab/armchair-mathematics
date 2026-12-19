```python
from collections import defaultdict
from functools import cache
from itertools import combinations

@cache
def templates(n, reductions):
    ans = []
    for mask in range(1, 1 << (n - 1)):
        if mask.bit_count() not in reductions:
            continue
        cuts = [0] + [i + 1 for i in range(n - 1) if not (mask >> i) & 1] + [n]
        blocks = tuple((a, b) for a, b in zip(cuts, cuts[1:]) if b - a > 1)
        ix = list(range(n))
        for a, b in blocks:
            ix[a:b] = reversed(ix[a:b])
        ans.append((mask, tuple(ix), blocks))
    return ans

@cache
def moves(n, reductions, asc):
    return tuple(op for op in templates(n, reductions) if op[0] & asc == op[0])

def ascents(p):
    return sum(1 << i for i in range(len(p) - 1) if p[i] < p[i + 1])

@cache
def inner(reductions, planes):
    # A word records fiber labels in score order. Equal labels cannot cross.
    start, goal = [], []
    permitted = 0
    for sizes in planes:
        a = len(start)
        for j in range(len(sizes)):
            start.extend([j] * sizes[j])
        for j in reversed(range(len(sizes))):
            goal.extend([j] * sizes[j])
        permitted |= ((1 << (len(start) - a - 1)) - 1) << a
    start, goal = tuple(start), tuple(goal)

    @cache
    def visit(p):
        if p == goal:
            return True
        for _, ix, _ in moves(len(p), reductions, ascents(p) & permitted):
            if visit(tuple(p[i] for i in ix)):
                return True
        return False

    result = visit(start)
    visit.cache_clear()
    return result

def run(n, outer_reductions, inner_reductions):
    start = tuple(range(n))
    goal = start[::-1]

    @cache
    def outer(p):
        if p == goal:
            return 1, ()
        count, live = 0, []
        for mask, ix, blocks in moves(n, outer_reductions, ascents(p)):
            q = tuple(p[i] for i in ix)
            suffixes = outer(q)[0]
            if suffixes:
                count += suffixes
                live.append((q, mask, tuple(p[a:b] for a, b in blocks)))
        return count, tuple(live)

    print("sites", n, "outer paths before inner tests", outer(start)[0], flush=True)
    stats, examples = defaultdict(list), {}
    for cuts in combinations(range(1, 10), n - 1):
        stops = (0,) + cuts + (10,)
        w = tuple(b - a for a, b in zip(stops, stops[1:]))
        shape = tuple(sorted(w, reverse=True))

        def edges(p):
            for q, mask, blocks in outer(p)[1]:
                planes = tuple(sorted(tuple(w[i] for i in block) for block in blocks))
                if inner(inner_reductions, planes):
                    yield q, mask

        @cache
        def count(p):
            return 1 if p == goal else sum(count(q) for q, _ in edges(p))

        total = count(start)
        stats[shape].append(total)
        if total and shape not in examples:
            p, path = start, []
            while p != goal:
                p, mask = next((q, m) for q, m in edges(p) if count(q))
                path.append(mask)
            examples[shape] = (w, path)
        count.cache_clear()

    for shape, counts in sorted(stats.items()):
        print("fiber shape", shape, "orders", len(counts),
              "surviving orders", sum(c > 0 for c in counts),
              "compatible outer paths summed over orders", sum(counts),
              "max per order", max(counts), "example (weights, flip masks)",
              examples.get(shape), flush=True)
    print("inner memo", inner.cache_info(), flush=True)
    outer.cache_clear()

# With six sites an event leaves four blocks. With eight it leaves six or four.
# In the second branch no spatial secant may reduce the line count by four.
run(6, (2,), (2, 4))
run(8, (2, 4), (2,))
```
