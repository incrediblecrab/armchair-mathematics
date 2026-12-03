```python
from collections import Counter
from itertools import combinations
import networkx as nx

def profile(g):
    edges = [frozenset(e) for e in g.edges()]
    maximal = edges + [frozenset([v]) for v in g if not g.degree(v)]
    required = {a | b for a, b in combinations(edges, 2) if a.isdisjoint(b)}
    return maximal, required

graphs = [g for g in nx.graph_atlas_g() if len(g) == 7 and g.number_of_edges() == 9]
counts = Counter()
survivors = []
for g in graphs:
    maximal, required = profile(g)
    k = len(required)
    counts[k] += 1
    # Distinct four-mark unions require distinct hosts through each of the
    # six free coordinates. A coordinate belongs to just ten indexed hosts.
    if k <= 10:
        core = set.intersection(*(set(r) for r in required))
        used = set.union(*(set(r) for r in required))
        survivors.append((g.name, k, len(core), len(used), len(maximal)-9))
print("isomorphism classes:", len(graphs))
print("number of forced distinct hosts -> classes:", sorted(counts.items()))
print("survivors (atlas name, forced hosts, common marks, used marks, isolated):")
print(survivors)

# Q-T lies in D for the shifts T of hosts through Q. A strict win requires
# >=6 distinct hosts by the mark-incidence bound. Compute the possible
# stabilizer sizes of Q-T using the rounded Kneser inequality.
for n in range(25, 41):
    strata = {}
    for h in range(1, 11):
        if n % h == 0:
            ts = [t for t in range(6, 11)
                  if ((6+h-1)//h + (t+h-1)//h - 1)*h <= 10]
            if ts:
                strata[h] = ts
    if any(n % p == 0 for p in range(2, int(n**0.5)+1)):
        print("n, possible stabilizer order -> indexed shift counts:", n, strata)
```
