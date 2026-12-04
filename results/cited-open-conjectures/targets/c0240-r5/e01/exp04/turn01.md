```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations_with_replacement
from operator import and_
import networkx as nx

ms = range(2, 7)
def shift_mask(cols, i):
    return sum(1 << ((c+i) % 7) for c in cols)

L = [shift_mask((0, 1, 3), i) for i in range(7)]
E = [shift_mask((2, 4), i) for i in range(7)]
profiles = defaultdict(list)
for u in range(128):
    for v in range(128):
        s = 0
        for i in range(7):
            if (u & v & L[i]) == L[i]:
                if (u & E[i]) == E[i]:
                    s |= 1 << i
                if (v & E[i]) == E[i]:
                    s |= 1 << (7+i)
        if s:
            profiles[s].append((u, v))

# Equal nonempty signatures form a clique and have identical external neighbors.
g = nx.Graph()
g.add_nodes_from(profiles)
for a in profiles:
    g.add_edges_from((a, b) for b in profiles if a < b and a & b)
print("profiles, signatures, edges:", sum(map(len, profiles.values())),
      len(g), g.number_of_edges(), flush=True)

W = {s: [sum(((1 << (m-1))-1)**(7-v.bit_count()) for u,v in ps)
         for m in ms] for s, ps in profiles.items()}
target = [1 << (4*m-2) for m in ms]
best = [0]*5
nonstar = [0]*5
winners = [None]*5
counts = Counter()
for clique in nx.find_cliques(g):
    common = reduce(and_, clique)
    counts[bool(common)] += 1
    totals = list(map(sum, zip(*(W[s] for s in clique))))
    for j,w in enumerate(totals):
        if not common:
            nonstar[j] = max(nonstar[j], w)
        if w > best[j]:
            best[j], winners[j] = w, tuple(sorted(clique))

print("maximal cliques (common witness / no common witness):",
      counts[True], counts[False])
for j,m in enumerate(ms):
    print("m, optimum, target, best without common witness:",
          m, best[j], target[j], nonstar[j])
    if best[j] <= target[j]:
        continue
    sigs = winners[j]
    ps = [p for s in sigs for p in profiles[s]]
    # Bit index x in Z/(7m) represents (x mod 7, x mod m).
    n = 7*m
    B = {x for x in range(n) if x%7 in (0,1,3)
         or (x%7 in (2,4) and x%m == 0)}
    translates = [sum(1 << ((x+t)%n) for x in B) for t in range(n)]
    cores = [sum(1 << x for x in range(n)
                 if ((u if x%m == 0 else v) >> (x%7)) & 1) for u,v in ps]
    failures = sum(not any((a & b & t) == t for t in translates)
                   for a,b in combinations_with_replacement(cores, 2))
    exact_size = sum(((1 << (m-1))-1)**(7-v.bit_count()) for u,v in ps)
    assert failures == 0 and exact_size == best[j] and len(B) == 3*m+2
    print("CERTIFICATE: B residues, allowed signatures, size, bad core pairs:",
          sorted(B), sigs, exact_size, failures)
```
