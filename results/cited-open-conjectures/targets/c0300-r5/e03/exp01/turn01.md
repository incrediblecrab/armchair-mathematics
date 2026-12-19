```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import lcm
import networkx as nx
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
from pysat.solvers import Minisat22

p = F(3, 8)

def ring(L):
    g = nx.Graph()
    for i in range(L):
        g.add_edges_from([(i, (i+1) % L), (i, L+i), (L+i, L+(i+2) % L)])
    return g

def edge(u, v):
    return tuple(sorted((u, v)))

def placements(g):
    ok, emb = nx.check_planarity(g)
    assert ok and nx.node_connectivity(g) == 3
    seen, triples = set(), set()
    for u, v in emb.edges():
        if (u, v) not in seen:
            f = emb.traverse_face(u, v, seen)
            assert len(set(f)) == len(f)
            edges = [edge(f[i-1], f[i]) for i in range(len(f))]
            triples.update(tuple(sorted(t)) for t in combinations(edges, 3))
    autos = list(nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
    reps = []
    while triples:
        t = min(triples)
        orbit = {tuple(sorted(edge(a[u], a[v]) for u, v in t)) for a in autos}
        assert orbit <= triples
        reps.append((t, len(orbit)))
        triples -= orbit
    return reps

def insert(g, t):
    h = g.copy()
    n = len(g)
    for i, (u, v) in enumerate(t):
        h.remove_edge(u, v)
        h.add_edges_from([(u, n+i), (n+i, v), (n+i, n+3)])
    assert all(d == 3 for _, d in h.degree()) and not any(nx.triangles(h).values())
    return h

def mwis(g, weights):
    adj = [sum(1 << u for u in g[v]) for v in range(len(g))]
    @lru_cache(None)
    def rec(m):
        if not m:
            return 0
        v = (m & -m).bit_length()-1
        rest = m ^ (1 << v)
        return max(rec(rest), weights[v] + rec(rest & ~adj[v]))
    return rec(sum(1 << v for v,w in enumerate(weights) if w > 0))

def local_upper(g):
    x = len(g)-1
    terms = sorted(g[x])
    # A pentagon through x has four other vertices of marginal 3/8.
    for a,b in combinations(terms, 2):
        if any(g.has_edge(u,v) for u in g[a] if u != x for v in g[b] if v != x):
            return 4
    return 5  # x and any one terminal are adjacent

def eight(g, k, budget=4000):
    x = len(g)-1
    term = min(g[x])
    def lit(v,c):
        return 8*v+c+1
    with Minisat22() as s:
        for v in range(x):
            if v != term:
                for cs in combinations(range(8), 6):
                    s.add_clause([lit(v,c) for c in cs])
        for v,cs in [(x, range(k)), (term, range(k,k+3))]:
            for c in range(8):
                s.add_clause([lit(v,c) if c in cs else -lit(v,c)])
        for u,v in g.edges():
            for c in range(8):
                s.add_clause([-lit(u,c), -lit(v,c)])
        s.conf_budget(budget)
        if s.solve_limited() is not True:
            return None
        pos = set(t for t in s.get_model() if t > 0)
    colors = [sum(1 << c for c in [c for c in range(8) if lit(v,c) in pos][:k if v == x else 3])
              for v in range(x+1)]
    assert all(m.bit_count() == (k if v == x else 3) for v,m in enumerate(colors))
    assert all(not (colors[u] & colors[v]) for u,v in g.edges())
    return colors

def exact_lower(r, A):
    ids = np.flatnonzero(r.x > 1e-10)
    B = A[:, ids]
    def check(masses):
        if any(q < 0 for q in masses) or sum(masses) != 1:
            return None
        totals = [sum((q for q,b in zip(masses,row) if b), F(0)) for row in B]
        if min(totals[:-1]) < p:
            return None
        return totals[-1]
    masses = [F(float(r.x[i])).limit_denominator(10**7) for i in ids]
    z = check(masses)
    if z is None:
        import sympy as sp
        tight = np.flatnonzero(np.abs(B[:-1] @ r.x[ids] - float(p)) < 1e-8)
        D = np.vstack([np.ones(len(ids), dtype=int), B[tight]])
        rhs = [8] + [3]*len(tight)
        _, _, piv = qr(D.T.astype(float), pivoting=True, mode='economic')
        rows = piv[:len(ids)]
        sol = sp.Matrix(D[rows].tolist()).inv() * sp.Matrix([rhs[j] for j in rows])
        masses = [F(int(q.p), 8*int(q.q)) for q in sol]
        z = check(masses)
    assert z is not None
    return z, list(zip(ids.tolist(), masses))

def strict_witness(g,A):
    r = linprog(np.ones(A.shape[1]), A_ub=-A, b_ub=-np.ones(len(g)), method="highs-ds")
    assert r.success
    ws = [F(float(-q)).limit_denominator(10**7) for q in r.ineqlin.marginals]
    d = lcm(*(w.denominator for w in ws))
    w = [int(d*t) for t in ws]
    m = mwis(g,w)
    assert min(w) >= 0 and 8*m < 3*sum(w)
    print("STRICT WITNESS: edges", sorted(edge(*e) for e in g.edges()),
          "weights", w, "alpha_w", m, "8alpha_w",8*m,"3sum",3*sum(w), flush=True)

def boundary(g):
    k = local_upper(g)
    colors = eight(g,k)
    if colors is not None:
        return F(k,8), ("eight masks, bit c = row c", colors)
    # Maximizing the marginal at x is equivalent to maximizing the
    # empty-terminal probability. Other marginals can be thinned afterward,
    # so maximal independent sets suffice for this covering formulation.
    cols = list(nx.find_cliques(nx.complement(g)))
    A = np.zeros((len(g),len(cols)), dtype=np.int8)
    for j,S in enumerate(cols):
        A[S,j] = 1
    r = linprog(-A[-1], A_ub=-A[:-1], b_ub=np.full(len(g)-1,-float(p)),
                A_eq=np.ones((1,len(cols))), b_eq=[1.], method="highs-ds")
    if r.status == 2:
        strict_witness(g,A)
        raise SystemExit
    assert r.success, r.message
    z, support = exact_lower(r,A)
    w = [F(float(-q)).limit_denominator(10**7) for q in r.ineqlin.marginals] + [F(1)]
    d = lcm(*(a.denominator for a in w))
    iw = [int(d*a) for a in w]
    maximum = mwis(g,iw)
    assert min(iw) >= 0 and z == (maximum - p*sum(iw[:-1]))/d
    if z < p:
        strict_witness(g,A)
        raise SystemExit
    return z, ("integer dual", iw, maximum, "primal (row bitmask,probability)",
               [(sum(1<<v for v in cols[j]),str(q)) for j,q in support])

for L in (8,12,16):
    parent = ring(L)
    reps = placements(parent)
    children, hist, labeled, best = [], Counter(), Counter(), None
    for triple,orbit_size in reps:
        g = insert(parent,triple)
        z,cert = boundary(g)
        hist[str(z)] += 1
        labeled[str(z)] += orbit_size
        if best is None or z < best[0]:
            best = (z,triple,cert)
        if not any(nx.is_isomorphic(g,h) for _,h in children):
            children.append((triple,g))
    print("L",L,"first orbits by exact z",dict(hist),"labeled",dict(labeled),
          "distinct children",len(children),"minimum certificate",best, flush=True)
    print("second-round parent triples and orbit counts",
          [(t,len(placements(h))) for t,h in children], flush=True)
```
