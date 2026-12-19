```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import lcm, gcd
import networkx as nx
import numpy as np
from scipy.optimize import linprog

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def move(m, p):
    return sum(1 << p[v] for v in bits(m))

C = nx.cycle_graph(8)
C.add_edges_from([(0, 4), (1, 5)])
graphs = [C] + [nx.from_graph6_bytes(s.encode()) for s in (
    "OBOGcSC_HG?R_??Gg?@?@", "OIOGcSC_HG?R_??Gc??_@",
    "O]?GOKG?[@GBG?C?__?C@", "OAOg_S?_cA?dK??KoCB??",
    "OIO__SC_cAOCK??K`_??X")]
adj, deg, aut, maxima, buckets = [], [], [], [], []
color_ids = {}

for i, G in enumerate(graphs):
    n = len(G)
    a = [sum(1 << v for v in G[u]) for u in range(n)]
    d = [x.bit_count() for x in a]
    assert min(d) >= 2 and max(d) <= 3 and not any(nx.triangles(G).values())
    assert nx.check_planarity(G)[0]
    group = [tuple(f[u] for u in range(n))
             for f in nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter()]
    sets = [0]
    for v in range(n):
        sets += [m | (1 << v) for m in sets if not m & a[v]]
    alpha = max(map(int.bit_count, sets))
    M = [m for m in sets if m.bit_count() == alpha]
    assert 8 * alpha == 3 * n
    adj.append(a); deg.append(d); aut.append(group); maxima.append(M)
    bucket = defaultdict(list)
    visited = set()
    for s in range(1, (1 << n) - 1):
        if s in visited or s.bit_count() < 3:
            # An admissible two-vertex nonclique would have two isolates;
            # each would have union degree at least 2+2.
            continue
        vs = tuple(bits(s))
        h = {v: (a[v] & s).bit_count() for v in vs}
        if any(d[v] - h[v] > 1 for v in vs):
            continue
        if sum(d[v] == 3 and h[v] == 2 for v in vs) > 4:
            # Such vertices must map to distinct degree-two seed vertices.
            continue
        stab = []
        for p in group:
            t = move(s, p)
            visited.add(t)
            if t == s:
                stab.append(p)
        c = h.copy()
        for _ in range(3):
            new = {}
            for v in vs:
                key = (c[v], tuple(sorted(c[u] for u in bits(a[v] & s))))
                new[v] = color_ids.setdefault(key, len(color_ids) + 10)
            c = new
        comps, todo = [], s
        while todo:
            front = todo & -todo
            comp = 0
            while front:
                comp |= front
                nb = 0
                for v in bits(front):
                    nb |= a[v]
                front = nb & s & ~comp
            comps.append(tuple(sorted(c[v] for v in bits(comp))))
            todo &= ~comp
        key = tuple(sorted(comps))
        bucket[key].append((s, vs, h, c, stab))
    buckets.append(bucket)
    print("seed, n, degree-two, alpha, #maximum, |Aut|, subset orbits:",
          i, n, d.count(2), alpha, len(M), len(group),
          sum(map(len, bucket.values())), flush=True)
assert max(d.count(2) for d in deg) <= 4

def maps(i, j, L, R):
    s, vs, h, c, ls = L
    t, ws, k, e, rs = R
    dom = {v: sum(1 << w for w in ws if c[v] == e[w] and h[v] == k[w]
                  and deg[i][v] + deg[j][w] - h[v] <= 3) for v in vs}
    mapping = {}
    seen = set()
    def rec(D):
        if not D:
            image = tuple(mapping[v] for v in vs)
            if image in seen:
                return
            for p in ls:
                for q in rs:
                    seen.add(tuple(q[mapping[p[v]]] for v in vs))
                    if i == j and s == t:
                        inv = {q[mapping[p[v]]]: v for v in vs}
                        seen.add(tuple(inv[v] for v in vs))
            yield mapping.copy()
            return
        v = min(D, key=lambda x: D[x].bit_count())
        for w in bits(D[v]):
            b = 1 << w
            rem = {u: m & ~b & (adj[j][w] if adj[i][v] >> u & 1 else ~adj[j][w])
                   for u, m in D.items() if u != v}
            if all(rem.values()):
                mapping[v] = w
                yield from rec(rem)
                del mapping[v]
    if all(dom.values()):
        yield from rec(dom)

def make_union(i, j, f):
    G = graphs[i].copy()
    rev = {w: v for v, w in f.items()}
    for w in graphs[j]:
        if w not in rev:
            rev[w] = len(G)
            G.add_node(rev[w])
    G.add_edges_from((rev[u], rev[v]) for u, v in graphs[j].edges)
    assert max(dict(G.degree()).values()) <= 3 and not any(nx.triangles(G).values())
    return G, rev

def mwis(G, weights):
    a = [sum(1 << v for v in G[u]) for u in range(len(G))]
    @lru_cache(None)
    def opt(s):
        if not s:
            return 0
        v = max(bits(s), key=lambda x: (s & a[x]).bit_count())
        t = s ^ (1 << v)
        return max(opt(t), weights[v] + opt(t & ~a[v]))
    return opt((1 << len(G)) - 1)

def trace_lp(i, j, f):
    A, B = maxima[i], maxima[j]
    s = sum(1 << v for v in f)
    ta = [m & s for m in A]
    tb = [sum(1 << v for v, w in f.items() if m >> w & 1) for m in B]
    traces = sorted(set(ta + tb))
    rows, rhs = [], []
    for side, M, k in [(0, A, i), (1, B, j)]:
        for v in [-1, *range(len(graphs[k]))]:
            x = [1 if v == -1 else (m >> v) & 1 for m in M]
            rows.append(x + [0]*len(B) if side == 0 else [0]*len(A) + x)
            rhs.append(8 if v == -1 else 3)
    for t in traces:
        rows.append([int(x == t) for x in ta] + [-int(x == t) for x in tb])
        rhs.append(0)
    r = linprog(np.zeros(len(A)+len(B)), A_eq=rows, b_eq=rhs, method="highs-ds")
    if not r.success:
        return None
    ids = np.flatnonzero(r.x > 1e-10).tolist()
    def valid(z):
        return all(x >= 0 for x in z) and all(
            sum(a[col]*x for col, x in zip(ids, z) if a[col]) == b
            for a, b in zip(rows, rhs))
    z = [F(float(r.x[col])).limit_denominator(10**6) for col in ids]
    if not valid(z):
        import sympy as sp
        X = sp.Matrix([[a[col] for col in ids] for a in rows])
        sol, params = X.gauss_jordan_solve(sp.Matrix(rhs))
        assert not params.rows
        z = [F(int(x.p), int(x.q)) for x in sol]
        assert valid(z)
    den = lcm(*(x.denominator for x in z))
    xA = [(A[col], int(x*den)) for col, x in zip(ids,z) if col < len(A)]
    xB = [(B[col-len(A)], int(x*den)) for col, x in zip(ids,z) if col >= len(A)]
    return 8*den, xA, xB

def strict_certificate(G):
    n = len(G)
    # For nonnegative weights, maximal independent sets suffice in the full dual.
    M = list(nx.find_cliques(nx.complement(G)))
    rows = [[int(v in I) for v in range(n)] + [-1] for I in M]
    r = linprog([0]*n+[1], A_ub=rows, b_ub=[0]*len(M),
                A_eq=[[1]*n+[0]], b_eq=[1], method="highs-ds")
    assert r.success
    q = [F(float(x)).limit_denominator(10**7) for x in r.x[:n]]
    D = lcm(*(x.denominator for x in q))
    w = [int(x*D) for x in q]
    g = gcd(*w)
    w = [x//g for x in w]
    alpha = mwis(G,w)
    assert min(w) >= 0 and alpha == max(sum(w[v] for v in I) for I in M)
    assert 8*alpha < 3*sum(w), ("unresolved; NOT a certified hit", list(G.edges))
    return w, alpha, sum(w)

stats, sizes, slack, certden = Counter(), Counter(), Counter(), Counter()
best = None
for i in range(len(graphs)):
    for j in range(i,len(graphs)):
        subcubic = planar = disconnected = 0
        for key in buckets[i].keys() & buckets[j].keys():
            for L in buckets[i][key]:
                for R in buckets[j][key]:
                    if i == j and L[0] > R[0]:
                        continue
                    for f in maps(i,j,L,R):
                        subcubic += 1
                        G, rev = make_union(i,j,f)
                        if not nx.check_planarity(G)[0]:
                            continue
                        planar += 1
                        disconnected += len(key) > 1
                        cert = trace_lp(i,j,f)
                        if cert is None:
                            w, aw, W = strict_certificate(G)
                            print("HIT", i,j,sorted(f.items()), "edges", sorted(G.edges()),
                                  "weights by vertex", w, "alpha_w,total", aw,W, flush=True)
                            raise SystemExit
                        D, x, y = cert
                        alpha = mwis(G,[1]*len(G))
                        gap = 8*alpha - 3*len(G)
                        sizes[len(f)] += 1; slack[gap] += 1; certden[D] += 1
                        score = (len(key)>1, gap>0, D==8, -len(x)-len(y), gap)
                        if best is None or score > best[0]:
                            best = (score, i,j,sorted(f.items()),len(G),alpha,D,x,y)
        stats["subcubic"] += subcubic
        stats["planar"] += planar
        stats["disconnected_planar"] += disconnected
        print("pair",i,j,"subcubic,planar,disconnected planar",subcubic,planar,disconnected,flush=True)
print("totals",dict(stats),"planar by shared order",sorted(sizes.items()),
      "by 8alpha-3n",sorted(slack.items()), "certificate denominators",sorted(certden.items()))
if best:
    _,i,j,f,n,alpha,D,x,y=best
    print("sample: seeds, left->right, n, alpha, common denominator",i,j,f,n,alpha,D)
    print("left (hex mask,numerator)",[(hex(m),z) for m,z in x])
    print("right (hex mask,numerator)",[(hex(m),z) for m,z in y])
```
