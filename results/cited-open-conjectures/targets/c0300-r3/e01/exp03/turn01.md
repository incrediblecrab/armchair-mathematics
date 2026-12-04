```python
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd, lcm
from types import SimpleNamespace

import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import block_diag, csc_matrix, hstack

def tri(a, b, c):
    return tuple(sorted((a, b, c)))

def edge_faces(faces):
    d = defaultdict(list)
    for a, b, c in sorted(faces):
        d[a, b].append(c)
        d[a, c].append(b)
        d[b, c].append(a)
    return d

def triangulations(n):
    # The diagonal-flip graph of simple sphere triangulations of fixed order is connected.
    faces = set(combinations(range(4), 3))
    for v in range(4, n):
        a, b, c = min(faces)
        faces.remove((a, b, c))
        faces.update((tri(a, b, v), tri(a, c, v), tri(b, c, v)))
    buckets, queue = defaultdict(list), deque()

    def insert(fs):
        ef = edge_faces(fs)
        g = nx.Graph()
        g.add_edges_from(ef.keys())
        deg = dict(g.degree())
        sig = tuple(sorted(tuple(sorted(deg[u] for u in g[v])) for v in g))
        if not any(nx.is_isomorphic(g, h) for h in buckets[sig]):
            buckets[sig].append(g)
            queue.append((fs, ef, min(deg.values())))

    insert(faces)
    while queue:
        fs, ef, mindeg = queue.popleft()
        yield fs, mindeg
        for (a, b), (c, d) in ef.items():
            if tuple(sorted((c, d))) not in ef:
                insert((fs - {tri(a, b, c), tri(a, b, d)}) |
                       {tri(a, c, d), tri(b, c, d)})

def dual(fs):
    faces = sorted(fs)
    ix = {f: i for i, f in enumerate(faces)}
    g = nx.Graph()
    g.add_nodes_from(range(len(faces)))
    for (a, b), (c, d) in edge_faces(fs).items():
        g.add_edge(ix[tri(a, b, c)], ix[tri(a, b, d)])
    assert all(d == 3 for _, d in g.degree()) and not any(nx.triangles(g).values())
    return g

def g6(g):
    return nx.to_graph6_bytes(g, header=False).decode().strip()

def rat(x):
    return F(float(x)).limit_denominator(10**6)

def integer_scale(xs):
    d = lcm(*(x.denominator for x in xs))
    return d, [int(d*x) for x in xs]

def distribution(labels, values):
    out = {s: rat(x) for s, x in zip(labels, values) if x != 0 and rat(x) != 0}
    assert all(x > 0 for x in out.values())
    return out

def load(x, v):
    return sum(p for s, p in x.items() if (s >> v) & 1)

def wt(s, w):
    return sum(x for v, x in enumerate(w) if (s >> v) & 1)

def heavy(s):
    return int((s & 7).bit_count() >= 2)

def piece(g, r, special):
    terminals = sorted(g[r])
    order = terminals + sorted(set(g) - {r} - set(terminals))
    ix = {v: i for i, v in enumerate(order)}
    h = nx.Graph()
    h.add_nodes_from(range(len(order)))
    h.add_edges_from((ix[a], ix[b]) for a, b in g.edges() if r not in (a, b))
    n = len(h)
    adj = [sum(1 << u for u in h[v]) for v in range(n)]
    sets = [0]
    for v in range(n):
        sets += [s | (1 << v) for s in sets if not (s & adj[v])]
    # Within an exact mask, adding an available nonterminal never hurts either LP.
    cols = [s for s in sets if all((s & ((1 << v) | adj[v])) for v in range(3, n))]
    V = np.array([[(s >> v) & 1 for s in cols] for v in range(n)], dtype=int)
    M = np.array([[int((s & 7) == m) for s in cols] for m in range(8)], dtype=int)
    res = linprog([heavy(s) for s in cols], A_ub=-V, b_ub=[-3/8]*n,
                  A_eq=np.ones((1, len(cols))), b_eq=[1], method="highs-ds")
    if res.status == 2:
        sep = linprog(np.ones(len(cols)), A_ub=-V, b_ub=[-1]*n, method="highs-ds")
        assert sep.success
        _, w = integer_scale([rat(-x) for x in sep.ineqlin.marginals])
        mw = max(wt(s, w) for s in sets)
        assert min(w) >= 0 and 8*mw < 3*sum(w)
        print("INFEASIBLE LOCAL PIECE", sorted(h.edges()), w, mw, flush=True)
        return None
    assert res.success, res.message
    x = distribution(cols, res.x)
    assert sum(x.values()) == 1 and min(load(x, v) for v in range(n)) >= F(3, 8)
    score = sum(p for s, p in x.items() if heavy(s))
    d, w = integer_scale([rat(-t) for t in res.ineqlin.marginals])
    assert min(w) >= 0
    intercept = min(d*heavy(s) - wt(s, w) for s in sets)
    assert score == F(8*intercept + 3*sum(w), 8*d)
    if special:
        assert score == F(1, 8)
    return SimpleNamespace(h=h, n=n, sets=sets, cols=cols, V=V, M=M, score=score,
                           parent=g6(g), root=r, special=special, bip=nx.is_bipartite(g))

parents, counts = [], {}
for n, expected in zip(range(4, 11), (1, 1, 2, 5, 14, 50, 233)):
    ts = list(triangulations(n))
    assert len(ts) == expected, (n, len(ts), expected)
    gs = [dual(fs) for fs, degree in ts if degree >= 4]
    counts[2*n-4] = len(gs)
    parents.extend((g, False) for g in gs)
print("triangle-free cubic polyhedra by order:", counts, flush=True)

k = nx.complete_graph(4)
k.remove_edges_from([(0, 1), (2, 3)])
nx.add_path(k, [0, 4, 5, 1])
nx.add_path(k, [2, 6, 7, 3])
parents.append((k, True))

pieces = []
root_count = 0
for g, special in parents:
    autos = list(nx.algorithms.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
    unseen = {v for v in g if g.degree(v) == 3}
    while unseen:
        r = min(unseen)
        unseen -= {a[r] for a in autos}
        root_count += 1
        p = piece(g, r, special)
        if p is not None:
            pieces.append(p)

def histogram(values):
    return [(str(q), k) for q, k in sorted(Counter(values).items())]

top = sorted(pieces, key=lambda p: (-p.score, p.bip, not p.special, p.n, p.parent, p.root))[:8]
print("root orbits / feasible:", root_count, len(pieces))
print("exact local minimum histogram:", histogram(p.score for p in pieces))
print("largest sum of two minima:", 2*top[0].score)
print("rank, parent graph6, deleted vertex, piece graph6 (terminals 0,1,2), minimum:")
for i, p in enumerate(top):
    print(i, repr(p.parent), p.root, repr(g6(p.h)), str(p.score))
print(flush=True)

def coupled(a, b, perm):
    remap = [sum(1 << perm[k] for k in range(3) if (m >> k) & 1) for m in range(8)]
    allowed = [(i, j) for i in range(8) for j in range(8) if not (remap[i] & j)]
    t, u, v = len(allowed), len(a.cols), len(b.cols)
    Z = np.zeros((16, t), dtype=int)
    for k, (i, j) in enumerate(allowed):
        Z[i, k] = Z[8+j, k] = 1
    eq = hstack([block_diag((a.M, b.M)), -csc_matrix(Z)], format="csc")
    ub = hstack([-block_diag((a.V, b.V)), csc_matrix((a.n+b.n, t))], format="csc")
    # Unit coverage; minimizing total joint mass gives chi_f itself.
    res = linprog([0]*(u+v) + [1]*t, A_ub=ub, b_ub=[-1]*(a.n+b.n),
                  A_eq=eq, b_eq=[0]*16, method="highs-ds")
    assert res.success, res.message
    x = distribution(a.cols, res.x[:u])
    y = distribution(b.cols, res.x[u:u+v])
    J = distribution(allowed, res.x[u+v:])
    q = sum(J.values())
    for side, X in enumerate((x, y)):
        assert all(sum(p for s, p in X.items() if (s & 7) == m) ==
                   sum(p for ij, p in J.items() if ij[side] == m) for m in range(8))
    assert all(load(X, k) >= 1 for H, X in ((a, x), (b, y)) for k in range(H.n))

    _, w = integer_scale([rat(-z) for z in res.ineqlin.marginals])
    assert min(w) >= 0 and max(w) > 0
    divisor = gcd(*w)
    w = [z // divisor for z in w]
    tables = []
    for H, ws in ((a, w[:a.n]), (b, w[a.n:])):
        tab = [-1]*8
        for s in H.sets:
            m = s & 7
            tab[m] = max(tab[m], wt(s, ws))
        assert min(tab) >= 0
        tables.append(tab)
    mw = max(tables[0][i] + tables[1][j] for i, j in allowed)
    assert q == F(sum(w), mw), (q, w, mw)
    return q, w, tables, mw, x, y, J

values, best = [], None
for i, a in enumerate(top):
    for j in range(i, len(top)):
        b = top[j]
        for perm in permutations(range(3)):
            result = coupled(a, b, perm)
            q = result[0]
            values.append(q)
            if best is None or q > best[0]:
                best = (q, i, j, perm, result)

q, i, j, perm, (_, w, tables, mw, x, y, J) = best
a, b = top[i], top[j]
edges = sorted(tuple(sorted(e)) for e in
               list(a.h.edges()) + [(a.n+s, a.n+t) for s, t in b.h.edges()] +
               [(k, a.n+perm[k]) for k in range(3)])
g = nx.Graph(edges)
assert nx.check_planarity(g)[0] and not any(nx.triangles(g).values())
assert max(dict(g.degree()).values()) <= 3 and len(g) == a.n+b.n
print("exact coupled chi_f histogram:", histogram(values))
print("cases / strict obstructions:", len(values), sum(z > F(8, 3) for z in values))
print("maximum:", str(q), "ranks:", (i, j), "matching:", perm)
print("edges:", edges)
print("integer weights:", w, "exact-mask maxima:", tables,
      "8*MWIS:", 8*mw, "3*total:", 3*sum(w))
for label, X in (("left independent-set bitmasks", x), ("right independent-set bitmasks", y),
                 ("joint terminal masks", J)):
    keys = sorted(X)
    denominator, numerators = integer_scale([X[k]/q for k in keys])
    print(label, "probabilities as (key,numerator) /", denominator, ":", list(zip(keys, numerators)))
```
