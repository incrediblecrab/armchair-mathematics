```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm
from importlib.util import find_spec
from shutil import which
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc
from pysat.solvers import Solver

print("available generators:", {s: which(s) for s in
      ("plantri", "geng", "nauty-geng", "labelg", "nauty-labelg", "planarg", "fullgen") if which(s)})
print("canonical labeling:", {s: bool(find_spec(s)) for s in ("pynauty", "igraph")})

def g6(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode()

def masks(g):
    return [sum(1 << i for i in c) for c in nx.find_cliques(nx.complement(g))]

def bgraph():
    g = nx.cycle_graph(8)
    g.add_edges_from([(0, 4), (3, 7)])
    return g

q = nx.Graph()
for i in range(7):
    q.add_edges_from([(i, (i+1)%7), (i, i+7), (i+7, 7+(i+2)%7)])
q.remove_node(9)
q.remove_edge(0, 1)
q = nx.convert_node_labels_to_integers(q, ordering="sorted")
core16 = nx.from_graph6_bytes(b"OqMB?KO?G@?A?B?@?AO?B")
chain24 = nx.disjoint_union_all([bgraph() for _ in range(3)])
chain24.add_edges_from([(1, 9), (2, 10), (13, 17), (14, 18)])
assert nx.check_planarity(chain24)[0]

def novel(g, bank):
    h = nx.weisfeiler_lehman_graph_hash(g, iterations=5)
    if any(nx.is_isomorphic(g, other) for other in bank[h]):
        return False
    bank[h].append(g.copy())
    return True

# In a disconnected order-29 residual, the component slacks
# 8*alpha(C)-3*|C| are nonnegative and sum to 1. Removing at most
# two sites from a component cannot lower its independence number.
# Hence the two leaves must use three sites on one component (hitting
# every maximum set) and one on the other, or they extend an 11-set.
def reconstruct(left, right):
    r = nx.disjoint_union(left, right)
    components = list(nx.connected_components(r))
    families = []
    for c in components:
        ms = masks(r.subgraph(c))
        a = max(m.bit_count() for m in ms)
        assert 0 <= 8*a - 3*len(c) <= 1
        families.append([m for m in ms if m.bit_count() == a])
    assert len(r) == 29 and min(dict(r.degree()).values()) == 2
    for j in (0, 1):
        ports = sorted(v for v in components[j] if r.degree(v) == 2)
        others = sorted(v for v in components[1-j] if r.degree(v) == 2)
        for tri in combinations(ports, 3):
            t = sum(1 << v for v in tri)
            if not all(m & t for m in families[j]):
                continue
            for z in others:
                for s in tri:
                    a, b = [v for v in tri if v != s]
                    if r.has_edge(a, b):
                        continue
                    g = r.copy()
                    g.add_edges_from([(29,30),(29,31),(30,a),(30,b),(31,s),(31,z)])
                    if nx.check_planarity(g)[0]:
                        yield g

roots, descendants, maximal = defaultdict(list), defaultdict(list), []
def saturate(g):
    if not novel(g, descendants):
        return
    extendible = False
    for u,v in combinations([i for i in g if g.degree(i) < 3], 2):
        if g.has_edge(u,v) or any(t in g[v] for t in g[u]):
            continue
        h = g.copy()
        h.add_edge(u,v)
        if nx.check_planarity(h)[0]:
            extendible = True
            saturate(h)
    if not extendible:
        maximal.append(g)

for name, left, right in [("Q + named16", q, core16),
                          ("C5 + chain24", nx.cycle_graph(5), chain24)]:
    total = distinct = 0
    for g in reconstruct(left, right):
        total += 1
        if novel(g, roots):
            distinct += 1
            saturate(g)
    print(name, "legal reconstructions", total, "new isomorphism types", distinct)
print("edge-maximal descendants by edge count:", dict(Counter(g.number_of_edges() for g in maximal)))

def marked_six(ms):
    forbidden = set()
    for m in ms:
        forbidden.update(combinations([v+1 for v in range(32) if m >> v & 1], 3))
    cnf = CardEnc.atleast(list(range(1,33)), bound=6)
    with Solver(name="g3", bootstrap_with=cnf.clauses) as sol:
        for i,j,k in forbidden:
            sol.add_clause([-i,-j,-k])
        if sol.solve():
            return [i-1 for i in sol.get_model() if 1 <= i <= 32][:6]

def weight_certificate(g, allms, w):
    aw = max(sum(w[v] for v in g if m >> v & 1) for m in allms)
    assert min(w) >= 0 and 8*aw < 3*sum(w)
    print("COUNTEREXAMPLE graph6", g6(g), "weights", w, "alpha_w", aw,
          "8 alpha_w", 8*aw, "3 w(V)", 3*sum(w), flush=True)

def incidence(ms):
    return np.array([[(m >> v) & 1 for m in ms] for v in range(32)], dtype=float)

def test(g, example):
    allms = masks(g)
    assert nx.is_connected(g) and max(dict(g.degree()).values()) == 3
    assert max(m.bit_count() for m in allms) == 12
    ms = [m for m in allms if m.bit_count() == 12]
    t = marked_six(ms)
    if t is not None:
        weight_certificate(g, allms, [4+int(v in t) for v in range(32)])
        return "six-mark failure"
    A = np.vstack([np.ones(len(ms)), incidence(ms)])
    rhs = [1] + [3/8]*32
    sol = linprog(np.zeros(len(ms)), A_eq=A, b_eq=rhs, method="highs-ds")
    if sol.status == 2:
        B = incidence(allms)
        dual = linprog([0]*32+[1], A_ub=np.column_stack([B.T, -np.ones(len(allms))]),
                       b_ub=np.zeros(len(allms)), A_eq=[[1]*32+[0]], b_eq=[1],
                       method="highs-ds")
        assert dual.success
        for d in (10**4, 10**6, 10**8, 10**10, 10**12):
            w = [max(0, round(d*x)) for x in dual.x[:32]]
            if 8*max(sum(w[v] for v in g if m >> v & 1) for m in allms) < 3*sum(w):
                weight_certificate(g, allms, w)
                return "LP failure"
        raise ArithmeticError("Uncertified dual; retain graph " + g6(g))
    assert sol.success
    idx = np.flatnonzero(sol.x > 1e-10)
    p = [Fraction(float(sol.x[i])).limit_denominator(10**7) for i in idx]
    def verified(p):
        return (min(p) >= 0 and sum(p) == 1 and
                all(sum(x for i,x in zip(idx,p) if ms[i] >> v & 1) == Fraction(3,8)
                    for v in range(32)))
    if not verified(p):
        import sympy as sp
        a = sp.Matrix(A[:,idx].astype(int).tolist())
        x, free = a.gauss_jordan_solve(sp.Matrix([1]+[sp.Rational(3,8)]*32))
        assert not free.rows
        p = [Fraction(int(y.p),int(y.q)) for y in x]
    assert verified(p)
    if example:
        d = lcm(*(x.denominator for x in p))
        print("example graph6", g6(g), "number of 12-sets", len(ms),
              "distribution (hex mask, numerator), denominator", d,
              [(f"{ms[i]:08x}", int(d*x)) for i,x in zip(idx,p)])
    return "exactly balanced"

print("full tests:", dict(Counter(test(g, i == 0) for i,g in enumerate(maximal))))
```
