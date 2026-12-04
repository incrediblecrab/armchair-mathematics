```python
from itertools import permutations, product, combinations
from collections import Counter
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

Q = nx.Graph()
for i in range(7):
    Q.add_edges_from([(i, (i+1)%7), (i, 7+i), (7+i, 7+(i+2)%7)])
Q.remove_node(9)
Q.remove_edge(0, 1)
ports = (1, 2, 11)
V = sorted(Q)
edges = [(1 << a) | (1 << b) for a,b in Q.edges]
def independent(m):
    return not (m & (1 << 9)) and all((m & e) != e for e in edges)
def trace(m):
    return sum(((m >> v) & 1) << k for k,v in enumerate(ports))

sets = [m for m in range(1 << 14) if independent(m)]
table = {s:max(m.bit_count() for m in sets if trace(m) == s)
         for s in sorted({trace(m) for m in sets})}
print("Q: n, m, unit-weight trace maxima (bit order a1,a2,b4):",
      len(Q), Q.number_of_edges(), table)
A = Q.copy()
A.add_edges_from((14,v) for v in ports)
print("ports cofacial:", nx.check_planarity(A)[0])

masks = [m & ~(1 << 9) for m in
         [1234,1234,2472,3621,4948,6921,6980,6984,8362,8362,9747,9765,12821]]
assert all(independent(m) for m in masks)
cover = [sum((m >> v) & 1 for m in masks) for v in V]
counts = Counter(map(trace, masks))
print("local masks:", masks, "coverage:", cover, "trace multiplicities:", sorted(counts.items()))
assert min(cover) == 5 and max(table.values()) == 5

B = range(4)
S4 = list(permutations(B))
autos = {tuple(ports.index(f[v]) for v in ports)
         for f in nx.isomorphism.GraphMatcher(Q,Q).isomorphisms_iter()
         if {f[v] for v in ports} == set(ports)}
def localcan(row):
    return min(tuple(row[k] for k in g) for g in autos)
def orbit(a):
    out = set()
    for f in S4:
        b = [None]*4
        for i in B:
            b[f[i]] = localcan(tuple(f[j] for j in a[i]))
        out.add(tuple(b))
    return out
rows = [sorted({localcan(row) for row in permutations(j for j in B if j != i)}) for i in B]
remaining = set(product(*rows))
representatives = []
while remaining:
    a = min(remaining)
    representatives.append(a)
    remaining -= orbit(a)
print("local port symmetries:", sorted(autos), "assignment orbits:", len(representatives))

def coupling(a):
    links = [(i,1 << a[i].index(j),j,1 << a[j].index(i)) for i,j in combinations(B,2)]
    def ok(t):
        return all(not (t[i]&b and t[j]&c) for i,b,j,c in links)
    alpha = max(sum(table[s] for s in t) for t in product(table, repeat=4) if ok(t))
    tuples = [t for t in product(sorted(counts), repeat=4) if ok(t)]
    constraints = [(i,s) for i in B for s in sorted(counts)]
    H = np.array([[int(t[i] == s) for t in tuples] for i,s in constraints], dtype=int)
    rhs = [counts[s] for i,s in constraints]
    lp = linprog(np.zeros(len(tuples)), A_eq=H, b_eq=rhs, method="highs-ds")
    if not lp.success:
        return alpha, None
    ix = np.flatnonzero(lp.x > 1e-10)
    r = [Fraction(float(lp.x[k])).limit_denominator(10**6) for k in ix]
    def checked():
        return (all(x >= 0 for x in r) and sum(r) == 13 and
                all(sum(x for k,x in zip(ix,r) if tuples[k][i] == s) == counts[s]
                    for i,s in constraints))
    if not checked():
        import sympy as sp
        sol, params = sp.Matrix(H[:,ix].tolist()).gauss_jordan_solve(sp.Matrix(rhs))
        assert not params.rows
        r = [Fraction(int(x.p),int(x.q)) for x in sol]
    assert checked()
    return alpha, [(tuples[k],x) for k,x in zip(ix,r)]

alphas, denominators, unresolved = Counter(), Counter(), []
example = None
planar = 0
for a in representatives:
    G = nx.Graph()
    for i in B:
        G.add_edges_from(((i,u),(i,v)) for u,v in Q.edges)
    for i,j in combinations(B,2):
        G.add_edge((i,ports[a[i].index(j)]), (j,ports[a[j].index(i)]))
    assert max(dict(G.degree()).values()) <= 3 and not any(nx.triangles(G).values())
    planar += nx.check_planarity(G)[0]
    alpha, cert = coupling(a)
    alphas[alpha] += 1
    if cert is None:
        unresolved.append(a)
    else:
        d = lcm(*(x.denominator for t,x in cert))
        denominators[d] += 1
        if example is None or d < example[0]:
            example = (d, a, [(t,int(d*x)) for t,x in cert])
print("planar orbits:", planar, "unweighted alpha histogram:", dict(alphas))
print("exactly certified min_w alpha_w = 5/13:", sum(denominators.values()),
      "coupling denominators in units of 1/13:", dict(denominators))
print("example (d, port-to-neighbor rows, compatible tuples with mass numerator over 13*d):", example)
print("orbits needing unrestricted local distributions:", len(unresolved), "first:", unresolved[:1])
```
