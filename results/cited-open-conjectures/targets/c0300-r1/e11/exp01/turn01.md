```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import lcm
from pathlib import Path
import networkx as nx
import numpy as np
from scipy.optimize import linprog

p = F(3, 8)
print("Local census inputs:", sorted(f.name for f in Path(".").iterdir()
      if f.is_file() and any(k in f.name.lower() for k in ("patch", "census", "threeport", "3port"))))

def rational(x):
    return F(float(x)).limit_denominator(10**6)

def integers(q):
    d = lcm(*(x.denominator for x in q))
    a = [int(x*d) for x in q]
    dtype = np.int64 if d + sum(map(abs, a)) < 2**59 else object
    return d, np.array(a, dtype=dtype)

def adjacency(g):
    return [sum(1 << u for u in g[v]) for v in range(len(g))]

def unrestricted(g):
    n = len(g)
    assert nx.check_planarity(g)[0] and max(dict(g.degree()).values()) <= 3
    assert not any(nx.triangles(g).values()) and not nx.number_of_selfloops(g)
    sets = list(nx.find_cliques(nx.complement(g)))
    B = np.zeros((n, len(sets)), dtype=np.int8)
    for j, s in enumerate(sets):
        B[s, j] = 1
    r = linprog(np.ones(len(sets)), A_ub=-B, b_ub=-np.ones(n), method="highs-ds")
    assert r.success, r.message
    js = np.flatnonzero(r.x > 0)
    d, a = integers([rational(r.x[j]) for j in js])
    assert min(a) >= 0 and min(B[:, js] @ a) >= d
    _, w = integers([rational(-x) for x in r.ineqlin.marginals])
    w = list(map(int, w))
    assert min(w) >= 0
    adj = adjacency(g)
    @lru_cache(None)
    def mwis(s):
        if not s:
            return 0
        v = max((i for i in range(n) if s >> i & 1),
                key=lambda i: (adj[i] & s).bit_count())
        t = s ^ (1 << v)
        return max(mwis(t), w[v] + mwis(t & ~adj[v]))
    A, W = mwis((1 << n)-1), sum(w)
    assert F(W, A) == F(int(sum(a)), d)
    print("Unrestricted graph:", "n", n, "edges", sorted(g.edges()),
          "weights", w, "W", W, "A", A, "chi_f", str(F(W, A)),
          "8A-3W", 8*A-3*W, flush=True)

def patch(g, ports):
    n = len(g)
    assert set(g) == set(range(n)) and len(set(ports)) == 3
    assert all(g.degree(v) <= 2 for v in ports)
    assert all(not g.has_edge(u, v) for u, v in combinations(ports, 2))
    adj = adjacency(g)
    sets = [0]
    for v in range(n):
        sets += [s | (1 << v) for s in sets if not s & adj[v]]
    mask = sum(1 << v for v in ports)
    k = [(s & mask).bit_count() for s in sets]
    M = np.array([[1]*len(sets)] +
                 [[(s >> v) & 1 for s in sets] for v in range(n)] +
                 [[h == 0 for h in k]], dtype=np.int8)
    c = np.array([h >= 2 for h in k], dtype=np.int8)
    r = linprog(c, A_eq=M[:-1], b_eq=[1]+[float(p)]*n,
                A_ub=-M[-1:], b_ub=[-float(p)], method="highs-ds")
    if not r.success:
        assert r.status == 2, r.message
        h = g.copy()
        h.add_edges_from((n, v) for v in ports)
        print("Empty-mask LP reported infeasible; testing capped graph.", flush=True)
        unrestricted(h)
        raise SystemExit
    js = np.flatnonzero(r.x > 0)
    d, a = integers([rational(r.x[j]) for j in js])
    mass = M[:, js] @ a
    assert min(a) >= 0 and mass[0] == d
    assert all(8*int(x) == 3*d for x in mass[1:-1]) and 8*int(mass[-1]) >= 3*d
    opt = F(int(c[js] @ a), d)
    y = [rational(x) for x in r.eqlin.marginals] + [rational(-r.ineqlin.marginals[0])]
    h, b = integers(y)
    assert y[-1] >= 0 and np.all(M.T @ b <= h*c.astype(np.int64))
    assert opt == y[0] + p*sum(y[1:])
    cert = (sorted(tuple(sorted(e)) for e in g.edges()), ports, d,
            [(sets[j], int(t)) for j, t in zip(js, a) if t],
            F(int(mass[-1]), d), tuple(map(str, y)))
    if opt > F(1, 2):
        print("Patch optimum", opt, "certificate", cert, flush=True)
        double = nx.disjoint_union(g, g)
        double.add_edges_from((v, n+v) for v in ports)
        unrestricted(double)
        raise SystemExit
    return opt, cert

def run(label, cases):
    hist, worst, witness = Counter(), None, None
    for g, ports in cases:
        q, cert = patch(g, ports)
        hist[q] += 1
        if worst is None or q > worst:
            worst, witness = q, cert
    print(label, "count", sum(hist.values()), "exact optima",
          {str(q): hist[q] for q in sorted(hist)}, flush=True)
    if witness:
        print("Worst example (edges, ports, denominator, (set mask,numerator),"
              " empty probability, dual [constant,vertices,empty]):", witness, flush=True)

def deletions(g):
    for x in g:
        if g.degree(x) != 3:
            continue
        ports = tuple(g[x])
        h = g.copy()
        h.remove_node(x)
        lab = {v: i for i, v in enumerate(sorted(h))}
        yield nx.relabel_nodes(h, lab), tuple(sorted(lab[v] for v in ports))

B = nx.Graph([(0,2),(0,3),(1,2),(1,3),(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)])
cap = nx.cycle_graph(5)
cap.add_edges_from([(4,5),(5,6),(6,0),(6,7),(7,8),(8,1),(8,9),(9,10),(10,2)])
cap.add_edges_from((11+i, 11+(i+1)%5) for i in range(5))
cap.add_edges_from(zip((3,5,7,9,10), range(11,16)))
run("Sharp block: all degree-three vertex deletions", deletions(B))
run("Sharp pentagon cap: all vertex deletions", deletions(cap))

def cycle_patches(n):
    sym = [tuple((a+j*i) % n for i in range(n)) for a in range(n) for j in (1,-1)]
    def allowed(u, v):
        return min(abs(u-v), n-abs(u-v)) >= 3
    def match(rest):
        if not rest:
            yield ()
        else:
            u = rest[0]
            for j, v in enumerate(rest[1:], 1):
                if allowed(u, v):
                    for tail in match(rest[1:j]+rest[j+1:]):
                        yield ((u,v),)+tail
    for P in combinations(range(n), 3):
        if any((u-v) % n in (1,n-1) for u,v in combinations(P,2)):
            continue
        images = [tuple(sorted(t[i] for i in P)) for t in sym]
        if P != min(images):
            continue
        stab = [t for t, image in zip(sym, images) if image == P]
        for chords in match(tuple(i for i in range(n) if i not in P)):
            if any(tuple(sorted(tuple(sorted((t[u], t[v]))) for u,v in chords)) < chords
                   for t in stab):
                continue
            g = nx.cycle_graph(n)
            g.add_edges_from(chords)
            g.add_edges_from((n,v) for v in P)
            if nx.check_planarity(g)[0]:
                g.remove_node(n)
                yield g, P

for n in (7, 9, 11, 13):
    run(f"C{n} plus matching on nonports, dihedral presentation orbits", cycle_patches(n))
```
