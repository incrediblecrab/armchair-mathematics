```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import lcm
from shutil import which
from subprocess import check_output
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

start = monotonic()
geng = which("nauty-geng") or which("geng")
print("generators:", geng, which("plantri"), flush=True)

def cores(n):
    if geng:
        return [nx.from_graph6_bytes(s) for s in
                check_output([geng, "-cq", "-d3", "-D3", str(n)]).splitlines()]
    adj = [0] * n
    buckets = defaultdict(list)
    def visit(v, fresh):
        if v == n:
            key = tuple(sorted(tuple(sorted((a & b).bit_count() for b in adj))
                               for a in adj))
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from((i, j) for i in range(n) for j in range(i)
                             if adj[i] >> j & 1)
            if not any(nx.is_isomorphic(G, H) for H in buckets[key]):
                buckets[key].append(G)
            return
        if v == fresh:
            return
        need = 3 - adj[v].bit_count()
        old = [i for i in range(v + 1, fresh)
               if not (adj[v] >> i & 1) and adj[i].bit_count() < 3]
        for k in range(max(0, need - n + fresh), min(need, len(old)) + 1):
            end = fresh + need - k
            for sub in combinations(old, k):
                targets = sub + tuple(range(fresh, end))
                for i in targets:
                    adj[i] ^= 1 << v
                    adj[v] ^= 1 << i
                visit(v + 1, end)
                for i in targets:
                    adj[i] ^= 1 << v
                    adj[v] ^= 1 << i
    visit(0, 1)
    return [G for b in buckets.values() for G in b]

def dihedral(x):
    return min(y[i:] + y[:i] for y in (x, x[::-1]) for i in range(len(x)))

def edge(u, v):
    return (u, v) if u < v else (v, u)

def faces(G, embedding):
    n = len(G)
    if nx.node_connectivity(G) == 3:
        seen = set()
        return {dihedral(tuple(embedding.traverse_face(u, v, seen)))
                for u in G for v in G[u] if (u, v) not in seen}
    nbr = [tuple(G[v]) for v in G]
    darts = {(u, v) for u in G for v in G[u]}
    out = set()
    for bits in range(0, 1 << n, 2):
        rot = [r[::-1] if bits >> i & 1 else r for i, r in enumerate(nbr)]
        step = {(u, v): (v, r[(i + 1) % 3])
                for v, r in enumerate(rot) for i, u in enumerate(r)}
        todo = darts.copy()
        walks = []
        while todo:
            d = next(iter(todo))
            walk = []
            while d in todo:
                todo.remove(d)
                walk.append(d[0])
                d = step[d]
            walks.append(tuple(walk))
        if n - G.number_of_edges() + len(walks) == 2:
            out.update(map(dihedral, walks))
    return out

def patches(G, emb):
    n = len(G)
    aut = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    tri = [{edge(i,j), edge(i,k), edge(j,k)} for i,j,k in combinations(range(n), 3)
           if G.has_edge(i,j) and G.has_edge(i,k) and G.has_edge(j,k)]
    seen = set()
    for f in sorted(faces(G, emb)):
        image = [dihedral(tuple(a[v] for v in f)) for a in aut]
        if f != min(image):
            continue
        walk = list(zip(f, f[1:] + f[:1]))
        es = sorted({edge(u, v) for u, v in walk})
        if any(t.isdisjoint(es) for t in tri):
            continue
        perms = {tuple(es.index(edge(a[u], a[v])) for u,v in es)
                 for a, fa in zip(aut, image) if fa == f}
        for ix in combinations_with_replacement(range(len(es)), 5):
            if any(tuple(sorted(g[i] for i in ix)) < ix for g in perms):
                continue
            k = Counter(es[i] for i in ix)
            if any(t.isdisjoint(k) for t in tri):
                continue
            # A bridge has two boundary occurrences. Each of its subdivision
            # vertices can attach on either side, independently; along either
            # occurrence the chosen vertices must respect physical path order.
            positions = [(u,v,j) for (u,v), count in k.items() for j in range(count)]
            choices = [[i for i, (x,y) in enumerate(walk) if edge(x,y) == (u,v)]
                       for u,v,j in positions]
            for occurrence in product(*choices):
                order = tuple(pos for _,pos in sorted(zip(occurrence, positions),
                    key=lambda z: (z[0], z[1][2] if walk[z[0]][0] == z[1][0]
                                   else -z[1][2])))
                key = min(dihedral(tuple((*edge(a[u],a[v]),
                                         j if a[u] < a[v] else k[u,v]-1-j)
                                        for u,v,j in order)) for a in aut)
                if key in seen:
                    continue
                seen.add(key)
                H = G.copy()
                for (u,v), count in k.items():
                    H.remove_edge(u,v)
                    nx.add_path(H, [u, *(n + order.index((u,v,j)) for j in range(count)), v])
                J = H.copy()
                for i in range(5):
                    J.add_edge(n+i, n+5+i)
                    J.add_edge(n+5+i, n+5+(i+1)%5)
                assert nx.check_planarity(J)[0] and not any(nx.triangles(J).values())
                assert all(d == 3 for _,d in J.degree()) and not nx.number_of_selfloops(J)
                yield H, J, key

pairs = [(1 << i) | (1 << ((i+2)%5)) for i in range(5)]
pent = [0] + [1 << i for i in range(5)] + pairs
loss = [2 - max(s.bit_count() for s in pent if not s & p) for p in range(32)]

def eight_tickets(H, J, n):
    var = lambda v, t: 1 + 8*v + t
    clauses = [[var(v,t) for t in ts] for v in H for ts in combinations(range(8), 6)]
    clauses.extend([-var(u,t), -var(v,t)] for u,v in H.edges() for t in range(8))
    with Solver(name="g4", bootstrap_with=clauses) as solver:
        for single, mult in [(False,[2,1,1,2,2]), (True,[1,2,2,1,1])]:
            for shift in range(5):
                ring = [pairs[(i+shift)%5] for i in range(5) for _ in range(mult[i])]
                if single:
                    ring.append(1 << shift)
                ban = [-var(n+i,t) for t,s in enumerate(ring) for i in range(5) if s >> i & 1]
                if solver.solve(assumptions=ban):
                    yes = set(solver.get_model())
                    tickets = [(s << (n+5)) | sum(1 << v for v in H if var(v,t) in yes)
                               for t,s in enumerate(ring)]
                    assert all(sum((s >> v) & 1 for s in tickets) >= 3 for v in J)
                    assert all(not ((s >> u & 1) and (s >> v & 1))
                               for s in tickets for u,v in J.edges())
                    actual = F(sum(loss[(s >> n) & 31] for s in tickets), 8)
                    return actual, tickets
    return None, []

def masks(G):
    out = [0]
    for v in range(len(G)):
        adj = sum(1 << u for u in G[v] if u < v)
        out += [s | (1 << v) for s in out if not s & adj]
    return out

def exact_lp(H, n):
    allsets = masks(H)
    closed = [(1 << v) | sum(1 << u for u in H[v]) for v in range(n)]
    cols = [s for s in allsets if all(s & b for b in closed)]
    A = ((np.asarray(cols, dtype=np.int64)[None,:] >> np.arange(len(H))[:,None]) & 1).astype(float)
    r = linprog([loss[s >> n] for s in cols], A_ub=-A, b_ub=np.full(len(H), -3/8),
                A_eq=np.ones((1,len(cols))), b_eq=[1], method="highs-ds")
    assert r.success, (r.message, sorted(H.edges()))
    rat = lambda x: F(float(x)).limit_denominator(10**7)
    p = [(s,rat(x)) for s,x in zip(cols,r.x) if x > 0]
    assert sum(x for _,x in p) == 1
    assert min(sum(x for s,x in p if s >> v & 1) for v in H) >= F(3,8)
    opt = sum(x*loss[s >> n] for s,x in p)
    w = [rat(-z) for z in r.ineqlin.marginals]
    assert min(w) >= 0
    D = lcm(*(x.denominator for x in w))
    W = [int(x*D) for x in w]
    nz = [(1 << v,x) for v,x in enumerate(W) if x]
    t = min(D*loss[s >> n] - sum(x for b,x in nz if s & b) for s in allsets)
    assert opt == (F(t) + F(3,8)*sum(W))/D
    return opt, p, W + [D]*5

reported = set()
for n, known in [(6,2), (10,19), (12,85)]:
    graphs = cores(n)
    assert len(graphs) == known, (n, len(graphs))
    hist, joined, types = Counter(), Counter(), Counter()
    for G in graphs:
        planar, emb = nx.check_planarity(G)
        if not planar:
            continue
        kind = "bridged" if nx.has_bridges(G) else "bridgeless"
        types[kind] += 1
        for H,J,key in patches(G,emb):
            bound, tickets = eight_tickets(H,J,n)
            if bound == 0:
                opt = F(0)
            else:
                opt, p, W = exact_lp(H,n)
                tag = (n, opt, len(set(x for x in W if x > 0)) > 1)
                if opt > 0 and (tag not in reported or opt > F(1,8)):
                    S = masks(J)
                    alpha = max(s.bit_count() for s in S)
                    aw, win = max((sum(x for v,x in enumerate(W) if s >> v & 1),s) for s in S)
                    assert 3*sum(W) - 8*aw == 8*W[-1]*(opt-F(1,8))
                    print("positive example", n, kind, "loss", str(opt),
                          "joined graph6", nx.to_graph6_bytes(J, header=False).strip().decode(),
                          "edges", sorted(J.edges()), "sets", len(S), "alpha", alpha,
                          "weights", W, "alpha_w", aw, "maximizer", hex(win),
                          "patch distribution", [(hex(s),str(x)) for s,x in p],
                          "joined 8 tickets", [hex(s) for s in tickets], flush=True)
                    reported.add(tag)
                    if opt > F(1,8):
                        raise SystemExit("strict certificate")
            hist[kind,str(opt)] += 1
            joined["certified" if tickets else "not found"] += 1
        if monotonic()-start > 260:
            print("partial order", n, "cores processed by type", dict(types),
                  "exact losses", dict(hist), "joined", dict(joined), flush=True)
            raise SystemExit
    print("complete order", n, "planar cores", dict(types), "placement orbits by loss",
          dict(hist), "joined 8-ticket certificates", dict(joined),
          "elapsed", round(monotonic()-start,1), flush=True)
```
