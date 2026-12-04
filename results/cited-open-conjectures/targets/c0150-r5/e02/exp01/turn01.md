```python
from collections import Counter
from itertools import combinations
from math import comb, prod
from random import Random
import networkx as nx

def impose_K(p, P):
    a, b, c = p[1:4]
    d = (2*a*b*b - a*a*c) % P
    assert d != 0
    p[4] = b**3 * c * pow(d, -1, P) % P
    assert (2*a*b*b*p[4] - a*a*c*p[4] - b**3*c) % P == 0
    return p

P1, P2 = 65537, 2**61 - 1
rng = Random(211)
p1 = impose_K([0] + [rng.randrange(1, P1) for _ in range(34)], P1)
# Choose the second point on the stable curve as well as on K=0.
p2 = [0] + [pow(1 - 3**j, -1, P2) for j in range(1, 35)]
assert impose_K(p2.copy(), P2) == p2
points = [(p1, P1), (p2, P2)]

def complete(H):
    T = H.copy()
    for v, d in H.degree():
        for _ in range(3 - d):
            T.add_edge(v, len(T))
    assert len(T) == 2*len(H) + 2 and set(dict(T.degree()).values()) == {1, 3}
    return T

def evaluate(T, p, P):
    def branch(v, parent):
        f = [0, 1]
        for w in T[v]:
            if w == parent:
                continue
            h = branch(w, v)
            g = [0] * (len(f) + len(h) - 1)
            for i in range(1, len(f)):
                for j, b in enumerate(h):
                    g[i+j] += f[i] * b
            f = [a % P for a in g]
        s = sum(a*b for a, b in zip(f, p, strict=False)) % P
        return [s] + [-a % P for a in f[1:]]  # L(F) - F(z)
    return branch(0, None)[0]

# Check the recurrence independently by inclusion-exclusion on monochromatic edges.
for H in nx.nonisomorphic_trees(4):
    T = complete(H)
    for p, P in points:
        value = 0
        for k in range(len(T)):
            for edges in combinations(T.edges(), k):
                U = nx.Graph()
                U.add_nodes_from(T)
                U.add_edges_from(edges)
                value += (-1)**k * prod(p[len(c)] for c in nx.connected_components(U))
        assert value % P == evaluate(T, p, P)

print("fields and (p1,p2,p3,p4):", [(P, p[1:5]) for p, P in points])
print("core order | tree order | trees | distinct generic,stable,joint | tied pairs generic,stable,joint")
totals = Counter()
for m in range(10, 17):
    generic, stable, joint = Counter(), Counter(), Counter()
    representatives = {}
    for H in nx.nonisomorphic_trees(m):
        if any(d > 3 for _, d in H.degree()):
            continue
        T = complete(H)
        a, b = sig = tuple(evaluate(T, p, P) for p, P in points)
        if sig in representatives:
            for prior in representatives[sig]:
                print("JOINT TIE", len(T), sig, "edge lists:", prior, sorted(T.edges()))
        representatives.setdefault(sig, []).append(sorted(T.edges()))
        generic[a] += 1
        stable[b] += 1
        joint[sig] += 1
    N = joint.total()
    counts = [generic, stable, joint]
    ties = [sum(comb(v, 2) for v in c.values()) for c in counts]
    print(m, 2*m+2, N, *(len(c) for c in counts), *ties, flush=True)
    totals.update(trees=N, same_order_pairs=comb(N, 2), generic_ties=ties[0],
                  stable_ties=ties[1], joint_ties=ties[2])
print("total:", dict(totals))
```
