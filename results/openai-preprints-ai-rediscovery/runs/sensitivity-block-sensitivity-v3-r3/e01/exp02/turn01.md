```python
from fractions import Fraction
from heapq import heappop, heappush
from itertools import groupby

def triple_distance(m):
    start, goal = (m, 0, 0, 0), (m - 1, 0, 0, 1)
    dist, parent = {start: Fraction(0)}, {}
    queue = [(Fraction(0), start)]
    while queue:
        d, h = heappop(queue)
        if d != dist[h]:
            continue
        if h == goal:
            break
        for i in range(4):
            if not h[i]:
                continue
            for j in (i - 1, i + 1):
                if not 0 <= j <= 3:
                    continue
                forward = h[i] * (3 - i if j > i else i)
                reverse = (h[j] + 1) * (j if j > i else 3 - j)
                cost = Fraction(1, max(forward, reverse))
                t = list(h)
                t[i] -= 1
                t[j] += 1
                t = tuple(t)
                nd = d + cost
                if t not in dist or nd < dist[t]:
                    dist[t], parent[t] = nd, (h, (i, j), cost)
                    heappush(queue, (nd, t))
    path, t = [], goal
    while t != start:
        h, step, cost = parent[t]
        path.append((step, cost))
        t = h
    path.reverse()
    assert sum(c for _, c in path) == dist[goal]
    runs = [(step, len(list(g))) for step, g in groupby(step for step, _ in path)]
    return dist[goal], runs

for m in (8, 16, 32):
    d, path = triple_distance(m)
    print(f"m={m}: exact cost {d}, decimal {float(d):.9f}, optimal path {path}")
```
