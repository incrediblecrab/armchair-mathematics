```python
from collections import Counter, defaultdict
from itertools import combinations_with_replacement

# Minimum size of a pure-shore separator for one heavy arc, allowing
# a different D[Y] for each arc. No SAT, forward arcs, or column bounds.
def minimum_separator(H, u, v):
    best = 8
    for W in range(1, 128):
        if not (W >> u & 1):
            continue
        B = H[u] ^ (1 << v)
        demand = 0
        for i in range(7):
            if W >> i & 1:
                if i != u:
                    B |= H[i]
                demand = max(demand, 4 - H[i].bit_count())
        if B >> v & 1:
            continue
        # Rows in W can use exactly |W|-1+|T| different internal heads.
        # With no column bounds the rows can choose these independently.
        t = max(0, demand + 1 - W.bit_count())
        assert t <= 7 - W.bit_count()
        best = min(best, B.bit_count() + t)
    return best

hist = defaultdict(Counter)
total = Counter()
for name, core in [('path', (3, 6, 12)), ('star', (3, 5, 9))]:
    for a in combinations_with_replacement(range(4), 4):
        H = core + tuple(1 << x for x in a)
        costs = {(u, v): minimum_separator(H, u, v)
                 for u in range(7) for v in range(4) if H[u] >> v & 1}
        assert len(costs) == 10 and max(costs.values()) <= 3
        blocked = [u for (u, v), d in costs.items() if d > 2]
        signature = (sum(u < 3 for u in blocked), sum(u >= 3 for u in blocked))
        pattern = tuple(sorted(Counter(a).values(), reverse=True))
        hist[name, pattern][signature] += 1
        total[len(blocked)] += 1
        if name == 'path' and a == (0, 0, 1, 1):
            print('Paired-leaf path, exact minimum sizes by (Y-tail,X-head):', costs)

for key, counts in sorted(hist.items()):
    print(key, '(blocked subdivider arcs, blocked leaf arcs):', dict(sorted(counts.items())))
assert sum(total.values()) == 70
print('Number of individually impossible heavy arcs -> number of trees:', dict(sorted(total.items())))
print('Trees surviving even the independent single-arc tests:', total[0])
```
