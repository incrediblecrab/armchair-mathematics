```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt
import networkx as nx

# Independent audit of the global reductions used in turn 7. Compute both
# graph indices directly; do not use the proposed bridge or leaf formulas.
def metrics(G):
    ecc = {v: max(ds.values()) for v, ds in nx.all_pairs_shortest_path_length(G)}
    products = Counter(G.degree[u]*G.degree[v] for u, v in G.edges)
    return ecc, products

@lru_cache(None)
def squarefree(p):
    for s in range(isqrt(p), 0, -1):
        if p % (s*s) == 0:
            return s, p//(s*s)

def sign(c):
    terms = Counter()
    for p, k in c.items():
        s, f = squarefree(p)
        terms[f] += Fraction(k, s)
    terms = {f:k for f,k in terms.items() if k}
    if not terms:
        return 0
    bits = 32
    while True:
        S = 1 << bits
        lo = hi = 0
        for f, k in terms.items():
            a = isqrt(S*S//f)
            b = a + int(a*a*f != S*S)
            lo += k*(a if k>0 else b)
            hi += k*(b if k>0 else a)
        if lo > 0 or hi < 0:
            return 1 if lo > 0 else -1
        bits *= 2

def diff(x, y, subtract=0):
    c = x.copy()
    c.subtract(y)
    c[1] -= subtract
    return sign(c)

def add_path(G, v, length):
    tip = v
    for _ in range(length):
        w = max(G)+1
        G.add_edge(tip, w)
        tip = w
    return tip

@lru_cache(None)
def path_replacement(A, a, h):
    H = A.copy()
    add_path(H, a, h+1)
    return metrics(H)

atlas = [G for G in nx.graph_atlas_g() if len(G) and nx.is_connected(G)]
rooted = [(G, v, h) for G in atlas if len(G)<=5
          for v,h in nx.eccentricity(G).items()]
bridge = Counter()
for A, a, ha in rooted:
    for B, b, hb in rooted:
        if hb > ha:
            continue
        n = len(A)
        G = A.copy()
        G.add_nodes_from(n+w for w in B)
        G.add_edges_from((n+u, n+v) for u,v in B.edges)
        G.add_edge(a, n+b)
        ecc, R = metrics(G)
        newecc, newR = path_replacement(A, a, hb)
        assert all(ecc[v] == newecc[v] for v in A)
        assert min(ecc.values()) == min(newecc.values())
        s = diff(R, newR)
        assert s >= 0
        strict_size = B.number_of_edges() > hb
        bridge[strict_size, s] += 1
        if not strict_size:
            assert s == 0

print("Bridge replacements, ordered rooted atlas sides through 5 vertices")
print("(fewer edges, sign of old R minus new R):", sorted(bridge.items()))

cores = [G for G in atlas if 3<=len(G)<=6 and not list(nx.bridges(G))]
cores += [nx.cycle_graph(14), nx.circular_ladder_graph(12)]
fan = nx.cycle_graph(24)
fan.add_edges_from((0,j) for j in range(2, 15, 2))
cores.append(fan)

shorten, duplicate = Counter(), Counter()
for C in cores:
    for v in C:
        for length in range(3,8):
            G = C.copy()
            add_path(G, v, length-2)
            ecc0, R0 = metrics(G)
            tip = max(G)
            add_path(G, tip, 2)
            ecc1, R1 = metrics(G)
            dr = min(ecc1.values()) - min(ecc0.values())
            s = diff(R1, R0, subtract=1)
            assert dr in (0,1) and s >= 0
            shorten[dr,s] += 1
        for short, long in ((1,1),(1,2),(2,2)):
            G = C.copy()
            tip = add_path(G, v, short)
            add_path(G, v, long)
            ecc1, R1 = metrics(G)
            if min(ecc1.values()) < 3:
                continue
            G.remove_node(tip)
            ecc0, R0 = metrics(G)
            assert all(ecc1[w] == ecc0[w] for w in G)
            assert min(ecc1.values()) == min(ecc0.values())
            assert diff(R1, R0) > 0
            duplicate[short,long] += 1

print("Two-edge path extensions (radius increase, sign of R increase minus 1):",
      sorted(shorten.items()))
print("Duplicate-root tip reductions preserving every remaining eccentricity:",
      sorted(duplicate.items()))
```
