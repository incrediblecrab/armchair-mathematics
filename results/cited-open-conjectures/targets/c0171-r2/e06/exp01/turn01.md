```python
from collections import Counter
from functools import lru_cache
from math import isqrt
import networkx as nx
import sympy as sp

# A Counter represents sum_p c[p]/sqrt(p), including the integer term p=1.
Q = 10**24

@lru_cache(None)
def bounds(p):
    a = isqrt(Q*Q // p)
    return a, a + int(a*a*p != Q*Q)

def sub(a, b):
    c = a.copy()
    c.subtract(b)
    return c

def sign(c):
    lo = hi = 0
    for p, k in c.items():
        a, b = bounds(p)
        lo += k * (a if k >= 0 else b)
        hi += k * (b if k >= 0 else a)
    if lo > 0: return 1
    if hi < 0: return -1
    if lo == hi == 0: return 0
    z = sp.sign(sp.simplify(sum(k/sp.sqrt(p) for p,k in c.items() if k)))
    assert z in (-1, 0, 1), (c, z)
    return int(z)

def R(G):
    return Counter(G.degree(u)*G.degree(v) for u,v in G.edges())

def pairs(G):
    return sorted(Counter(tuple(sorted((G.degree(u), G.degree(v))))
                          for u,v in G.edges()).items())

def exact(c):
    return str(sp.simplify(sum(k/sp.sqrt(p) for p,k in c.items() if k)))

graphs = [g for g in nx.graph_atlas_g() if len(g) >= 2 and nx.is_connected(g)]
diam_equal = cap_tests = cap_equal = 0
cap_best = cap_obj = None
q_tests = Counter()

for A in graphs:
    ds = dict(nx.all_pairs_shortest_path_length(A))
    D = max(max(row.values()) for row in ds.values())
    # Twice the slack in Lemma 16: 2R - D - 2*sqrt(2) + 2.
    slack = Counter({p:2*k for p,k in R(A).items()})
    slack[1] += 2-D
    slack[2] -= 4
    s = sign(slack)
    assert s >= 0, ("diameter bound", list(A.edges()), exact(slack))
    diam_equal += (s == 0)

    L = max(3, D+1)
    for x in A:
        h = max(ds[x].values())
        if h == len(A)-1:  # exactly the endpoint-rooted paths
            continue
        H = A.copy()
        nx.add_path(H, [x, *range(len(A), len(A)+L)])
        assert nx.diameter(H) == L+h
        P = nx.path_graph(L+h+1)
        gap = sub(R(H), R(P))
        s = sign(gap)
        assert s >= 0
        cap_tests += 1
        cap_equal += (s == 0)
        if cap_best is None or sign(sub(gap, cap_best)) < 0:
            cap_best, cap_obj = gap, (sorted(A.edges()), x, h, L, pairs(H))
        d = A.degree(x)+1
        for q in (2, 3, 7, 31):
            # Replace the cap-edge contributions by those for actual degree q.
            actual = gap.copy()
            actual[2*d] -= 1
            actual[4] += 1
            actual[q*d] += 1
            actual[2*q] -= 1
            assert sign(sub(actual, gap)) >= 0
            q_tests[q] += 1

print("Lemma 16, connected atlas graphs tested / equality:", len(graphs), diam_equal)
print("Nonpath rooted caps tested / equality:", cap_tests, cap_equal)
print("Smallest exact capped excess over comparison path:", exact(cap_best), cap_obj)
print("Bridge boundary-degree checks:", sorted(q_tests.items()))

totals = Counter()
by_order = Counter()
best = obj = None
for B in graphs:
    if list(nx.bridges(B)):
        continue
    n = len(B)
    dist = dict(nx.all_pairs_shortest_path_length(B))
    ecc = {v:max(row.values()) for v,row in dist.items()}
    r = min(ecc.values())
    totals["bridgeless cores"] += 1
    if sign(sub(R(B), Counter({1:r+1}))) >= 0:
        continue
    totals["cores below unit gap"] += 1
    far = [sum(1 << u for u in B if dist[v][u] == r) for v in B if ecc[v] == r]
    for mask in range(1, 1 << n):
        if not all(mask & f for f in far):
            continue
        totals["center-hitting markings"] += 1
        marks = [v for v in B if mask >> v & 1]
        G = B.copy()
        G.add_edges_from((v, n+i) for i,v in enumerate(marks))
        e = nx.eccentricity(G)
        assert min(e.values()) == r+1
        gap = sub(R(G), Counter({1:r+1}))
        s = sign(gap)
        totals["strict violations"] += (s < 0)
        totals["equalities"] += (s == 0)
        by_order[n] += 1
        if best is None or sign(sub(gap, best)) < 0:
            best, obj = gap, (sorted(B.edges()), marks, pairs(G), sorted(e.items()))

print("One-leaf-per-mark search; markings counted on each labeled representative:",
      dict(totals), "by core order:", sorted(by_order.items()))
print("Least marked gap:", exact(best))
print("Core edges, marks, degree-pair counts, eccentricities:", obj)
```
