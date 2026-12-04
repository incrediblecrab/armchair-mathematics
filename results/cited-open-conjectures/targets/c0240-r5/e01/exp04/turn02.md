```python
from collections import Counter, defaultdict
from functools import reduce
from operator import and_
import networkx as nx

# Same B, now bound even families that are not unions of the proposed profiles.
L = [sum(1 << ((i+c) % 7) for c in (0, 1, 3)) for i in range(7)]
groups = defaultdict(list)
for full in range(128):
    sig = sum(1 << i for i, line in enumerate(L) if full & line == line)
    if sig:
        groups[sig].append(full)
g = nx.Graph()
g.add_nodes_from(groups)
g.add_edges_from((s,t) for s in groups for t in groups if s < t and s & t)
polys = Counter()
for clique in nx.find_cliques(g):
    if reduce(and_, clique):
        continue
    coeff = [0]*8
    for s in clique:
        for full in groups[s]:
            coeff[7-full.bit_count()] += 1
    assert not any(coeff[3:])
    polys[tuple(coeff[:3])] += 1
print("Full-column signatures, maximal cliques without a common line:",
      len(groups), sum(polys.values()))
print("Non-dominated (constant, linear, quadratic) mask-count triples:",
      sorted(p for p in polys if not any(
          p != r and all(a <= b for a,b in zip(p,r)) for r in polys)))

for m in range(2, 7):
    n = 7*m
    B = [x for x in range(n) if x%7 in (0,1,3)
         or (x%7 in (2,4) and x%m == 0)]
    translates = [sum(1 << ((x+t)%n) for x in B) for t in range(n)]

    # If all sets contain the same full line, rotate it to L[0].
    # Two XOR generators partition its supersets into incompatible quartets.
    A = D = 0
    for x in range(n):
        if x%7 not in (0,1,3):
            if (x%7 == 4) ^ (x%m == 1):
                D |= 1 << x
            else:
                A |= 1 << x
    assert A and D and not A & D
    misses = [sum((delta & t) == 0 for t in translates)
              for delta in (A, D, A^D)]
    assert misses == [0,0,0]
    q = (1 << m)-1
    upper_no_line = max(c+b*q+a*q*q for c,b,a in polys)
    upper_common_line = (1 << (4*m))//4
    canonical = 1 << (n-len(B))
    assert upper_no_line < canonical == upper_common_line
    print("m, no-common-line upper, quartet upper, canonical size, missed translates:",
          m, upper_no_line, upper_common_line, canonical, misses)
```
