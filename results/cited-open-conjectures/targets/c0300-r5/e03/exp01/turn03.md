```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Minisat22

def edge(u, v):
    return tuple(sorted((u, v)))

def insert(g, t):
    h = g.copy()
    n = len(g)
    for i, (u, v) in enumerate(t):
        h.remove_edge(u, v)
        h.add_edges_from([(u, n+i), (v, n+i), (n+i, n+3)])
    return h

base = nx.Graph()
for i in range(8):
    base.add_edges_from([(i, (i+1)%8), (i, 8+i), (8+i, 8+(i+2)%8)])
t1 = ((0, 1), (0, 7), (9, 15))
parent = insert(base, t1)
ok, emb = nx.check_planarity(parent)
assert ok and nx.node_connectivity(parent) == 3
seen, triples = set(), set()
for u, v in emb.edges():
    if (u, v) not in seen:
        f = emb.traverse_face(u, v, seen)
        es = [edge(f[i-1], f[i]) for i in range(len(f))]
        triples.update(tuple(sorted(t)) for t in combinations(es, 3))
autos = list(nx.isomorphism.GraphMatcher(parent, parent).isomorphisms_iter())
reps = []
while triples:
    t = min(triples)
    orbit = {tuple(sorted(edge(a[u], a[v]) for u, v in t)) for a in autos}
    assert orbit <= triples
    triples -= orbit
    reps.append((t, len(orbit)))
assert len(reps) == 36
t2, orbit_size = reps[9]
assert orbit_size == 2
g = insert(parent, t2)
n, x = len(g), len(g)-1
assert n == 24 and nx.check_planarity(g)[0]
assert all(d == 3 for _, d in g.degree()) and not any(nx.triangles(g).values())
print("Last unresolved placement: L=8, t1 =", t1, "t2 =", t2, "orbit size", orbit_size)

cols = sorted(sum(1 << v for v in S) for S in nx.find_cliques(nx.complement(g)))
A = np.array([[(m >> v) & 1 for m in cols] for v in range(n)], dtype=int)
p = F(3, 8)
r = linprog(-A[x], A_ub=-A[:x], b_ub=np.full(x, -float(p)),
            A_eq=np.ones((1, len(cols))), b_eq=[1], method="highs-ds")

def rat(y):
    return F(float(y)).limit_denominator(10**7)

def integerize(ws):
    d = lcm(*(w.denominator for w in ws))
    return d, [int(d*w) for w in ws]

def mwis(w):
    adj = [sum(1 << u for u in g[v]) for v in range(n)]
    @lru_cache(None)
    def opt(mask):
        if not mask:
            return 0
        bit = mask & -mask
        v = bit.bit_length()-1
        rest = mask ^ bit
        return max(opt(rest), w[v] + opt(rest & ~adj[v]))
    return opt((1 << n)-1)

def strict_certificate():
    s = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(n), method="highs-ds")
    assert s.success, s.message
    _, w = integerize([rat(-v) for v in s.ineqlin.marginals])
    a = mwis(w)
    assert min(w) >= 0 and 8*a < 3*sum(w)
    print("STRICT: edges", sorted(edge(*e) for e in g.edges()),
          "weights", w, "alpha_w", a, "8alpha_w", 8*a, "3w(V)", 3*sum(w))

if r.status == 2:
    strict_certificate()
    raise SystemExit
assert r.success, r.message
mass = {m: rat(y) for m, y in zip(cols, r.x) if y > 1e-10}
assert min(mass.values()) > 0 and sum(mass.values()) == 1
def marginal(v):
    return sum(q for m, q in mass.items() if m & (1 << v))
assert all(marginal(v) >= p for v in range(x))
z = marginal(x)
d, w = integerize([rat(-v) for v in r.ineqlin.marginals] + [F(1)])
a = mwis(w)
assert min(w) >= 0 and d == w[x] and z == (a - p*sum(w[:x])) / d
print("Exact z =", z, "dual nonzero (vertex,weight)",
      [(v,b) for v,b in enumerate(w) if b], "alpha_w =", a, "w[x] =", d)
if z < p:
    strict_certificate()
    raise SystemExit

# Delete surplus vertex appearances without changing the center marginal.
for v in range(x):
    delta = marginal(v)-p
    for m in sorted(list(mass)):
        if not delta:
            break
        if m & (1 << v):
            take = min(delta, mass[m])
            mass[m] -= take
            sub = m ^ (1 << v)
            mass[sub] = mass.get(sub, F(0)) + take
            delta -= take
    assert not delta
mass = {m:q for m,q in mass.items() if q}
assert sum(mass.values()) == 1 and all(marginal(v) == p for v in range(x))
assert marginal(x) == z
assert all(not ((m >> u & 1) and (m >> v & 1)) for m in mass for u,v in g.edges())
term = sum(1 << u for u in g[x])
assert sum(q for m,q in mass.items() if not (m & term)) == z

# Prefer a compact eight-row certificate if the exact optimum permits it.
short = None
if (8*z).denominator == 1:
    k = int(8*z)
    def lit(v,c):
        return 8*v+c+1
    with Minisat22() as s:
        for v in range(x):
            for cs in combinations(range(8), 6):
                s.add_clause([lit(v,c) for c in cs])
            for cs in combinations(range(8), 4):
                s.add_clause([-lit(v,c) for c in cs])
        for v,cs in [(x, range(k)), (min(g[x]), range(k,k+3))]:
            for c in range(8):
                s.add_clause([lit(v,c) if c in cs else -lit(v,c)])
        for u,v in g.edges():
            for c in range(8):
                s.add_clause([-lit(u,c), -lit(v,c)])
        s.conf_budget(100000)
        if s.solve_limited() is True:
            pos = set(s.get_model())
            short = [sum(1 << c for c in range(8) if lit(v,c) in pos) for v in range(n)]
            assert all(m.bit_count() == 3 for m in short[:x]) and short[x].bit_count() == k
            assert all(not (short[u] & short[v]) for u,v in g.edges())
            assert (255 ^ (short[x] | (short[min(g[x])]))).bit_count() == 5-k
if short is not None:
    print("Eight-row optimal certificate, vertex masks:", short)
else:
    den = lcm(*(q.denominator for q in mass.values()))
    print("Exact optimal distribution, denominator", den,
          "(independent-set bitmask, multiplicity):", sorted((m,int(q*den)) for m,q in mass.items()))
```
