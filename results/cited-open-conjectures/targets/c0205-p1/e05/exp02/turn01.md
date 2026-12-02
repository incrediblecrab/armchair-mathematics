```python
from itertools import combinations, product
from collections import Counter

V = frozenset(range(16))
L, R = frozenset(range(2, 6)), frozenset(range(10, 14))
host = {(u, v) for u in V for v in V
        if 1 <= abs(u - v) <= 4 or {u, v} in ({0, 5}, {10, 15})}
cuts = [frozenset(s) for j in range(4) for s in combinations(sorted(V), j)]
assert len(cuts) == 697

def adjacency(arcs):
    out = [set() for _ in V]
    inc = [set() for _ in V]
    for u, v in arcs:
        out[u].add(v)
        inc[v].add(u)
    return out, inc

def reach(adj, root, deleted):
    seen, todo = {root}, [root]
    while todo:
        for v in adj[todo.pop()] - deleted - seen:
            seen.add(v)
            todo.append(v)
    return seen

def failures(out, inc):
    bad = set()
    for s in cuts:
        live = V - s
        root = min(live)
        if reach(out, root, s) != live or reach(inc, root, s) != live:
            bad.add(s)
    return bad

print("Host arcs:", len(host), "host failed checks:", len(failures(*adjacency(host))))
forced = set()
for i in range(2, 10):
    p, q = set(range(i + 1)), set(range(i + 4, 16))
    crosses = {(u, v) for u, v in host
               if (u in p and v in q) or (u in q and v in p)}
    assert crosses == {(i, i + 4), (i + 4, i)}
    forced.update(crosses)
print("Certified compulsory arcs:", len(forced))

strong, counts = [], Counter()
for x, y in product(sorted(L), sorted(R)):
    arcs = host - {(0, x), (1, x), (y, 14), (y, 15)}
    out, inc = adjacency(arcs)
    bad = failures(out, inc)
    counts[len(bad)] += 1
    if not bad:
        strong.append((x, y))
    sl, sr = L - {x}, R - {y}
    assert reach(out, 0, sl) == {0, 1}
    assert reach(inc, 15, sr) == {14, 15}
    assert {sl, sr} <= bad
    print((x, y), "passed:", 697 - len(bad),
          "failed separators:", sorted(tuple(sorted(s)) for s in bad))

print("Failed-check count -> number of starts:", dict(sorted(counts.items())))
print("Strong starts:", strong, "eligible seeded trials:", 8 * len(strong))
```
