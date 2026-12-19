```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

V = range(14)  # a_i = i, b_i = 7+i
E = ([(i, (i+1) % 7) for i in range(7)]
     + [(i, 7+i) for i in range(7)]
     + [(7+i, 7+(i+2) % 7) for i in range(7)])
H = nx.Graph()
H.add_nodes_from(V)
H.add_edges_from(E)
assert len(H.edges) == 21 and set(dict(H.degree()).values()) == {3}
assert not any(nx.triangles(H).values())

edge_id = {frozenset(e): j for j, e in enumerate(E)}
perms = {
    tuple(edge_id[frozenset((f[u], f[v]))] for u, v in E)
    for f in nx.isomorphism.GraphMatcher(H, H).isomorphisms_iter()
}
def orbit(D):
    return {tuple(sorted(p[j] for j in D)) for p in perms}

def integers(xs):
    fs = [Fraction(float(x)).limit_denominator(10**6) for x in xs]
    den = lcm(*(x.denominator for x in fs))
    return [int(x * den) for x in fs], den

def optimum(G):
    sets = sorted(sum(1 << v for v in C)
                  for C in nx.find_cliques(nx.complement(G)))
    A = [[(s >> v) & 1 for v in V] for s in sets]
    r = linprog(-np.ones(14), A_ub=A, b_ub=np.ones(len(A)), method="highs-ds")
    assert r.success, r.message
    w, B = integers(r.x)
    c, T = integers(-r.ineqlin.marginals)
    assert min(w) >= 0 and min(c) >= 0
    assert max(sum(x*y for x, y in zip(row, w)) for row in A) == B
    assert min(sum(m*row[v] for m, row in zip(c, A)) for v in V) >= T
    q = Fraction(sum(w), B)
    assert q == Fraction(sum(c), T)
    return q, max(s.bit_count() for s in sets), w, B, {
        s: m for s, m in zip(sets, c) if m}, T

base_q, base_alpha, *_ = optimum(H)
print("Intact: alpha, chi_f, automorphism count:", base_alpha, base_q, len(perms))
planar = set()
orbits, labeled, alphas = Counter(), Counter(), Counter()
records = []
for k in range(5):
    seen = set()
    for D in combinations(range(21), k):
        if D in seen:
            continue
        O = orbit(D)
        seen.update(O)
        if any(D[:i] + D[i+1:] in planar for i in range(k)):
            planar.update(O)
            continue
        G = H.copy()
        G.remove_edges_from(E[j] for j in D)
        ok, embedding = nx.check_planarity(G)
        if not ok:
            continue
        embedding.check_structure()
        planar.update(O)
        q, alpha, w, B, cover, T = optimum(G)
        orbits[k, q] += 1
        labeled[k, q] += len(O)
        alphas[k, alpha] += len(O)
        records.append((q, D, w, B, cover, T))
        if q > Fraction(8, 3):
            edges = [(1 << u) | (1 << v) for u, v in G.edges]
            best = max(sum(w[v] for v in V if s & (1 << v))
                       for s in range(1 << 14)
                       if not any((s & e) == e for e in edges))
            assert best == B and 8*best < 3*sum(w)
            print("HIT: deleted edges, weights, max, total:", [E[j] for j in D],
                  w, best, sum(w))
    assert len(seen) == comb(21, k)
    print("k, labeled planar (including nonminimal):", k,
          sum(len(D) == k for D in planar))

print("Minimal only: k, exact chi_f, orbits, labeled")
for k, q in sorted(orbits):
    print(k, str(q), orbits[k, q], labeled[k, q])
print("Minimal labeled alpha counts (k, alpha):", sorted(alphas.items()))
if records:
    high = max(r[0] for r in records)
    q, D, w, B, cover, T = min((r for r in records if r[0] == high),
                               key=lambda r: (sum(r[4].values()), len(r[4]), r[1]))
    print("Top example: deleted endpoints, exact chi_f:", [E[j] for j in D], q)
    print("Lower certificate: weights, maximum independent weight:", w, B)
    print("Upper certificate: independent-set bitmask:multiplicity, min required coverage:",
          cover, T)
```
