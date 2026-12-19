```python
from itertools import combinations
from collections import Counter
import networkx as nx

# Can the upper bound of zero private arcs be certified by degrees alone,
# without SAT or even assuming that the selected heavy arcs hit every cut?
X, Y, Z = tuple(range(7)), tuple(range(7, 14)), (14, 15, 16)
R, C = Y + Z, X + Z
E = [(u, v) for u in R for v in C if u != v]
ALL = (1 << 17) - 1

def suffixes(order, S):
    A = 0
    yield A
    for v in reversed(order):
        if not (S >> v) & 1:
            A |= 1 << v
            yield A

for a in (1, 2):
    L = {(X[i], X[j]) for i in range(7) for j in range(i+1, min(7, i+4))}
    L |= {(Y[j], Y[i]) for i in range(7) for j in range(i+1, min(7, i+4))}
    link = {(X[4], Z[0]), *((X[5], z) for z in Z[1:]), *((X[6], z) for z in Z)}
    link |= {(Z[a-1], Y[4]), *((z, Y[5]) for z in Z if z != Z[a-1]),
             *((z, Y[6]) for z in Z)}
    L |= link
    r = [4 - sum(t == u for t, h in L) for u in R]
    c = [4 - sum(h == v for t, h in L) for v in C]
    assert sum(r) == sum(c) == 19

    masks = set()
    for k in range(3):
        for sep in combinations(range(17), k):
            S = sum(1 << v for v in sep)
            for x in suffixes(X, S):
                for y in suffixes(Y[::-1], S):
                    for z in range(8):
                        A = x | y | (z << 14)
                        B = ALL & ~(A | S)
                        if not A or not B or A & S:
                            continue
                        if any((A >> u) & (B >> v) & 1 for u, v in link):
                            continue
                        masks.add(sum(1 << j for j, (u, v) in enumerate(E)
                                      if (A >> u) & (B >> v) & 1))
    minimal = []
    for m in sorted(masks, key=lambda m: (m.bit_count(), m)):
        if not any(t & m == t for t in minimal):
            minimal.append(m)
    assert (len(masks), len(minimal)) == (2108, 198)

    # For any row subset I, at most sum_j min(c_j, available_ij(I))
    # of its required arcs can be placed OUTSIDE the cut mask.
    need = [sum(r[i] for i in range(10) if I >> i & 1) for I in range(1024)]
    jr = [(C.index(v), 1 << R.index(u)) for u, v in E]
    bounds, exact_weak = Counter(), Counter()
    for m in minimal:
        avail = [0] * 10
        for e, (j, b) in enumerate(jr):
            if not (m >> e) & 1:
                avail[j] |= b
        lb = max(need[I] - sum(min(d, (I & h).bit_count()) for d, h in zip(c, avail))
                 for I in range(1024))
        bounds[lb] += 1
        if lb < 2:
            G = nx.DiGraph()
            for i, d in enumerate(r):
                G.add_node(i, demand=-d)
            for j, d in enumerate(c):
                G.add_node(10 + j, demand=d)
            for e, (u, v) in enumerate(E):
                G.add_edge(R.index(u), 10+C.index(v), capacity=1, weight=(m >> e) & 1)
            exact_weak[nx.min_cost_flow_cost(G)] += 1
    print("a =", a, "row demands =", r, "column demands =", c)
    print("degree-only lower bound : number of minimal masks", sorted(bounds.items()))
    print("exact minimum crossing : count for bounds below 2", sorted(exact_weak.items()))
```
