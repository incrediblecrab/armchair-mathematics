```python
from collections import Counter
from itertools import combinations, product
import networkx as nx

# Rim 0..5; port 6+j meets j and j+3.
U = nx.cycle_graph(6)
U.add_edges_from((6+j, j+t) for j in range(3) for t in (0, 3))
P = nx.petersen_graph()
P.remove_node(0)
assert nx.is_isomorphic(U, P)
D = dict(nx.all_pairs_shortest_path_length(U))
r = (1, 1, 2, 3)
forbidden = [[(u, v) for u, v in combinations(range(9), 2) if D[u][v] <= s]
             for s in r]
def valid(c):
    return all(not (c[u] == c[v] == a)
               for a, pairs in enumerate(forbidden) for u, v in pairs)

local = {c for c in product(range(4), repeat=9) if valid(c)}
hist = Counter((c.count(2), c.count(3)) for c in local)
inactive = {c for c in local if 3 not in c}
assert len(inactive) == 2 and all(c[6:] == (2, 2, 2) for c in inactive)
assert all(c.count(3) <= 1 and c.count(2) >= 1 for c in local)
print("U diameter:", nx.diameter(U), "pairs at distance >=3:",
      [(u,v) for u,v in combinations(range(9),2) if D[u][v] >= 3])
print("all labelled U colourings by (#A,#B):", sorted(hist.items()))

# records: (is_active, set of ports facing active neighbours, B's port type, colours)
ports = frozenset(range(3))
records = {(False, ports, None, c) for c in inactive}
inputs = Counter()
for d in (1, 2, 3):
    for positions in combinations(range(3), d):
        active_ports = frozenset(positions)
        for fixed in product(range(2), repeat=d):
            if abs(2*sum(fixed)-d) > 1:
                continue
            inputs[d] += 1
            completions = 0
            for bits in product(range(2), repeat=3):
                if tuple(bits[j] for j in positions) != fixed or sum(bits) in (0, 3):
                    continue
                majority = frozenset(j for j in ports if bits[j] == int(sum(bits) >= 2))
                if not majority & active_ports:
                    continue
                completions += 1
                base = tuple(1-bits[i%3] for i in range(6)) + bits
                conflicts = [(i,(i+1)%6) for i in range(6) if base[i] == base[(i+1)%6]]
                assert len(conflicts) == 2 and not set(conflicts[0]) & set(conflicts[1])
                offered = set()
                for ea, eb in (conflicts, conflicts[::-1]):
                    for a, b in product(ea, eb):
                        if a%3 not in active_ports:
                            continue
                        c = list(base)
                        c[a], c[b] = 2, 3
                        c = tuple(c)
                        assert c in local
                        offered.add(b%3)
                        records.add((True, active_ports, b%3, c))
                assert offered == majority and len(offered) == 2
            assert completions > 0
print("balanced orientation inputs covered by active degree:", sorted(inputs.items()))
print("distinct labelled construction records:", len(records))

# Compute exact distances from each seam endpoint to each local colour.
ends = set()
for active, active_ports, target, c in records:
    for j in range(3):
        near = tuple(min((D[6+j][v] for v in range(9) if c[v] == a), default=10)
                     for a in range(4))
        ends.add((active, j in active_ports, c[6+j], target == j, near))
checked = Counter()
for x, y in product(ends, repeat=2):
    if (x[0], y[0]) != (y[1], x[1]):
        continue
    if x[0] and y[0] and x[2] == y[2]:
        continue
    if x[3] and y[3]:
        continue
    assert all(x[4][a] + 1 + y[4][a] > r[a] for a in range(4)), (x,y)
    checked[(x[0],y[0])] += 1
print("compatible ordered endpoint-profile pairs checked:", sorted(checked.items()))
print("minimum length of a simple path using two seams:",
      2 + min(D[6+i][6+j] for i,j in combinations(range(3),2)))
```
