```python
from math import comb
from itertools import combinations
import networkx as nx

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def solve(x, y, d):
    k, b = (x + 1)//2, (y - 2)//2
    free = 13 - (x + y - d)

    def count(t, i):
        return ((1 << free) * C(d, i) * C(x-d, t-i)
                * sum(C(y-d, r) for r in range(b-i+1)))

    H = sum(count(t, i) for t in range(k, x+1) for i in range(d+1))
    # Only traces with exactly k points in X can have a conflict.
    w = {i: count(k, i) for i in range(d+1) if count(k, i)}
    adj = {(i, j) for i in w for j in w if i+j in (d, d+1)}

    # Each allowed profile pair admits a coupling uniform on both classes:
    # in D and X\D take subsets with full union and minimum intersection;
    # in Q choose the two ranks independently with their binomial weights,
    # then choose disjoint subsets (their caps sum to <= |Q|).
    # On free coordinates use complementary subsets.
    G = nx.DiGraph()
    G.add_nodes_from(("s", "t"))
    for i, wi in w.items():
        G.add_edge("s", ("L", i), capacity=wi)
        G.add_edge(("R", i), "t", capacity=wi)
    for i, j in sorted(adj):
        G.add_edge(("L", i), ("R", j), capacity=H+1)
    nu, flow = nx.maximum_flow(G, "s", "t")
    f = {(i, j): flow[("L", i)][("R", j)] for i,j in sorted(adj)
         if flow[("L", i)][("R", j)]}
    assert sum(f.values()) == nu
    for i in w:
        assert sum(v for (a,b),v in f.items() if a == i) <= w[i]
        assert sum(v for (a,b),v in f.items() if b == i) <= w[i]

    # Independently enumerate covers: leave I uncovered on the left,
    # and cover all its neighbors on the right.
    cuts = []
    for r in range(len(w)+1):
        for I in combinations(w, r):
            J = tuple(sorted({j for i,j in adj if i in I}))
            cost = sum(w[i] for i in w if i not in I) + sum(w[j] for j in J)
            cuts.append((cost, I, J))
    cost, I, J = min(cuts)
    assert cost == nu
    if (x,y,d) in ((5,10,2), (7,6,1)):
        print((x,y,d), "traces:", H, "isolated above boundary:", H-sum(w.values()),
              "boundary weights:", w, "matching flow:", f,
              "cover (left,right):", (sorted(set(w)-set(I)), J),
              "matching = cover:", nu)
    return 2*H-nu

total = 0
for x in (3,5,7):
    for y in (6,8,10):
        ds = range(max(1, x+y-13), min(x,y)+1)
        vals = [solve(x,y,d) for d in ds]
        total += len(vals)
        print((x,y), "d starts at", ds.start, "exact optima:", vals,
              "strictly decreasing:", all(a>b for a,b in zip(vals, vals[1:])))
print("parents checked:", total)
```
