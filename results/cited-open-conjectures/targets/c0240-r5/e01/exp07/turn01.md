```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from time import monotonic
import networkx as nx

H = (4, 6, 7, 8, 9)

def requirements(h):
    B = {(x, y) for x in (0, 2) for y in range(h)}
    B.update(((1, 0), (3, 0), (1, 1), (4, 1)))
    assert gcd(5, h) == 1 and len(B) == 2*h + 4
    def translate(x, y):
        r = 0
        for a, b in B:
            layer = (b+y) % h
            r |= 1 << (5*min(layer, 2) + (a+x) % 5)
        return r
    rows = [translate(x, y) for x in range(5) for y in (0, 1, 2, h-1)]
    assert set(rows) == {translate(x, y) for x in range(5) for y in range(h)}
    return rows

R = requirements(4)
assert all(requirements(h) == R for h in H)
# A signature lists the translates contained in the least set of the profile.
counts = defaultdict(Counter)
for p in range(1 << 15):
    s = sum(1 << i for i, r in enumerate(R) if p & r == r)
    if s:
        counts[s][(p >> 10).bit_count()] += 1

weights = {}
targets = {}
for h in H:
    q = (1 << (h-2)) - 1
    w = weights[h] = {s: sum(c*q**(5-k) for k, c in a.items())
                      for s, a in counts.items()}
    T = targets[h] = 1 << (3*h-4)
    stars = [sum(v for s, v in w.items() if s & (1 << i)) for i in range(20)]
    assert stars[0] == max(stars) == T

# If a clique uses a singleton signature, it lies in that witness's star.
V = sorted(s for s in counts if s.bit_count() >= 2)
G = nx.Graph()
G.add_nodes_from(V)
G.add_edges_from((s, t) for s, t in combinations(V, 2) if s & t)
print("self-compatible profiles, signatures, nonsingleton signatures, induced edges:",
      sum(map(lambda a: sum(a.values()), counts.values())), len(counts), len(V),
      G.number_of_edges(), flush=True)

# Exact upper bound: in any clique, take its first vertex in the deletion order.
for h in H:
    w = weights[h]
    remaining = set(V)
    bound = 0
    while remaining:
        value, s = min((w[s] + sum(w[t] for t in G[s] if t in remaining), s)
                       for s in remaining)
        bound = max(bound, value)
        remaining.remove(s)
    print("h, target, nonsingleton deletion bound:", h, targets[h], bound, flush=True)

best = {h: 0 for h in H}
winner = {}
start = monotonic()
for ncl, K in enumerate(nx.find_cliques(G), 1):
    for h in H:
        val = sum(weights[h][s] for s in K)
        if val > best[h]:
            best[h], winner[h] = val, K[:]
    if ncl % 4096 == 0 and monotonic() - start > 100:
        print("partial enumeration:", ncl, best, flush=True)
        break
else:
    print("exhausted maximal nonsingleton cliques:", ncl)
    for h in H:
        print("h, exact nonsingleton optimum, exact overall optimum, target:",
              h, best[h], max(targets[h], best[h]), targets[h])

for h in H:
    if best[h] > targets[h]:
        K = sorted(winner[h])
        assert all(s & t for s in K for t in K)
        print("COUNTEREXAMPLE h, cardinality, signature list:", h, best[h], K)
```
