```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from time import monotonic

import networkx as nx
import numpy as np
from scipy.optimize import linprog

b = 10
start = monotonic()
em = nx.isomorphism.categorical_edge_match("m", 1)

def partitions(n, lo=2):
    if n == 0:
        yield ()
    for k in range(lo, n + 1):
        for p in partitions(n-k, k):
            yield (k,) + p

def pairings(v):
    if not v:
        yield ()
    for i in range(1, len(v)):
        for p in pairings(v[1:i] + v[i+1:]):
            yield ((v[0], v[i]),) + p

def add(g, u, v):
    if g.has_edge(u, v):
        g[u][v]["m"] += 1
    else:
        g.add_edge(u, v, m=1)

def catalog():
    # The complement of a perfect matching of a bridgeless cubic
    # multigraph is a spanning cycle partition, allowing digons.
    match = list(pairings(tuple(range(b))))
    buckets = defaultdict(list)
    out = []
    for parts in partitions(b):
        base = nx.Graph()
        s = 0
        for k in parts:
            for j in range(k):
                add(base, s+j, s+(j+1) % k)
            s += k
        for M in match:
            g = base.copy()
            for u, v in M:
                add(g, u, v)
            if not nx.is_biconnected(g):
                continue
            tri = nx.triangles(g)
            key = tuple(sorted((g.degree(v), tri[v],
                                tuple(sorted((g.degree(u), tri[u]) for u in g[v])))
                               for v in g))
            if any(nx.is_isomorphic(g, h, edge_match=em) for h in buckets[key]):
                continue
            buckets[key].append(g)
            if nx.check_planarity(g)[0]:
                out.append(g)
    return out

triples = [sum(1 << j for j in t) for t in combinations(range(8), 3)]
compat = [[sum(1 << j for j, y in enumerate(triples)
               if ((x & y).bit_count() in allowed))
           for x in triples] for allowed in ((1, 2), (0,))]
full = (1 << len(triples)) - 1
disjoint_anchor = triples.index(0b111000)

def eight_atom_certificate(edges, adj, D):
    # A direct bundle requires disjoint triples. On every other bundle
    # overlap 1 or 2 simultaneously satisfies *both* path inequalities.
    # A grid-search miss is not treated as an LP infeasibility result.
    dom = [full]*b
    if D:
        i = (D & -D).bit_length()-1
        u, v = edges[i]
        dom[u], dom[v] = 1, 1 << disjoint_anchor
    else:
        dom[0] = 1
    visits = 0
    def dfs(dom, rem):
        nonlocal visits
        if not rem:
            return dom
        visits += 1
        if visits > 100:
            return None
        u = min(rem, key=lambda v: dom[v].bit_count())
        rest = rem - {u}
        opts = dom[u]
        while opts and visits <= 100:
            bit = opts & -opts
            opts ^= bit
            i = bit.bit_length()-1
            child = dom.copy()
            child[u] = bit
            for v, e in adj[u]:
                child[v] &= compat[(D >> e) & 1][i]
                if not child[v]:
                    break
            else:
                sol = dfs(child, rest)
                if sol is not None:
                    return sol
        return None
    sol = dfs(dom, set(range(b)))
    if sol is None:
        return False
    colors = [triples[x.bit_length()-1] for x in sol]
    assert all(x.bit_count() == 3 for x in colors)
    for i, (u, v) in enumerate(edges):
        k = (colors[u] & colors[v]).bit_count()
        assert k == 0 if (D >> i) & 1 else k in (1, 2)
    return True

def integerize(values):
    f = [Fraction(float(t)).limit_denominator(10**7) if t else Fraction(0)
         for t in values]
    d = lcm(*(x.denominator for x in f))
    return np.array([int(x*d) for x in f], dtype=object), d

def witness(edges, m, choice):
    g = nx.Graph()
    g.add_nodes_from(range(b))
    n = b
    for (u, v), mi, k in zip(edges, m, choice):
        lengths = [1]+[3]*(mi-1) if k == -1 else [2]*k+[3]*(mi-k)
        for ell in lengths:
            path = [u, *range(n, n+ell-1), v]
            n += ell-1
            g.add_edges_from(zip(path, path[1:]))
    assert len(g) == n and nx.is_biconnected(g) and nx.check_planarity(g)[0]
    assert max(dict(g.degree()).values()) == 3 and not any(nx.triangles(g).values())
    sets = list(nx.find_cliques(nx.complement(g)))
    mat = np.zeros((len(sets), n), dtype=int)
    for i, I in enumerate(sets):
        mat[i, I] = 1
    r = linprog(-np.ones(n), A_ub=mat, b_ub=np.ones(len(sets)), bounds=(0, None))
    assert r.success
    w, _ = integerize(r.x)
    div = gcd(*w)
    w = [int(x)//div for x in w]
    A, W = max(sum(w[v] for v in I) for I in sets), sum(w)
    assert min(w) >= 0 and 8*A < 3*W
    print("STRICT WITNESS", sorted(tuple(sorted(e)) for e in g.edges()),
          "w", w, "W", W, "A", A, "8A-3W", 8*A-3*W, flush=True)
    raise SystemExit

V0 = np.array([[(z >> u) & 1 for z in range(1 << b)] for u in range(b)], dtype=int)

def exact_fallback(edges, m, D, stats):
    B0 = np.array([V0[u]*V0[v] for u, v in edges])
    direct = [i for i in range(len(edges)) if (D >> i) & 1]
    keep = ~np.any(B0[direct, :], axis=0)
    B = B0[:, keep]
    E = np.vstack((np.ones(int(sum(keep)), dtype=int), V0[:, keep]))
    rhs = np.array([8] + [3]*b)
    root = [(-1,) if i in direct else tuple(range(mi+1)) for i, mi in enumerate(m)]
    stack = [root]
    while stack:
        dom = stack.pop()
        U, ub = [], []
        for i, ks in enumerate(dom):
            if ks == (-1,):
                continue
            if max(ks) > 0:
                U.append(-B[i])
                ub.append(-1)
            if min(ks) < m[i]:
                U.append(B[i])
                ub.append(2)
        U = np.array(U, dtype=int).reshape((-1, E.shape[1]))
        ub = np.array(ub, dtype=int)
        r = linprog(np.zeros(E.shape[1]), A_eq=E, b_eq=rhs, A_ub=U, b_ub=ub,
                    bounds=(0, None), method="highs-ds")
        stats["LPs"] += 1
        if r.success:
            x, d = integerize(r.x)
            assert min(x) >= 0 and np.all(E @ x == rhs*d) and np.all(U @ x <= ub*d)
            continue
        assert r.status == 2, r.message
        split = next((i for i, ks in enumerate(dom) if len(ks) > 1), None)
        if split is None:
            witness(edges, m, [ks[0] for ks in dom])
        stats["box_splits"] += 1
        for k in dom[split]:
            child = dom.copy()
            child[split] = (k,)
            stack.append(child)

def cycles(p):
    rem = set(range(len(p)))
    out = []
    while rem:
        u = min(rem)
        C = 0
        while u in rem:
            C |= 1 << u
            rem.remove(u)
            u = p[u]
        out.append((C, (C & -C).bit_length()-1))
    return out

graphs = catalog()
print("10-branch planar cores", len(graphs), "catalog seconds",
      round(monotonic()-start, 1), flush=True)
tot = Counter()
for no, h in enumerate(graphs, 1):
    edges = sorted(tuple(sorted(e)) for e in h.edges())
    m = [h[u][v]["m"] for u, v in edges]
    s = len(edges)
    idx = {e:i for i,e in enumerate(edges)}
    adj = [[] for _ in range(b)]
    for i,(u,v) in enumerate(edges):
        adj[u].append((v,i))
        adj[v].append((u,i))
    perms = sorted({
        tuple(idx[tuple(sorted((p[u], p[v])))] for u,v in edges)
        for p in nx.isomorphism.GraphMatcher(h, h, edge_match=em).isomorphisms_iter()
    })
    aut = []
    for p in perms:
        # Chunk lookup makes permuting an edge mask independent of its density.
        tables = []
        for j in range(0,s,5):
            table = [0]
            for i in range(j, min(s,j+5)):
                table += [x | (1 << p[i]) for x in table]
            tables.append(table)
        aut.append((tables, cycles(p)))
    ts = [sum(1 << idx[e] for e in combinations(t,2)) for t in combinations(range(b),3)
          if all(e in idx for e in combinations(t,2))]
    seen = bytearray(1 << s)
    stats = Counter()
    for D in range(1 << s):
        if seen[D] or any(D & t == t for t in ts):
            continue
        fixed, stab = 0, 0
        for tables, cy in aut:
            im = sum(table[(D >> (5*j)) & 31] for j,table in enumerate(tables))
            seen[im] = 1
            if im == D:
                stab += 1
                fixed += prod(m[i]+1 for C,i in cy if not (C & D))
        assert fixed % stab == 0
        if eight_atom_certificate(edges, adj, D):
            stats["grid_patterns"] += 1
        else:
            stats["fallback_patterns"] += 1
            exact_fallback(edges, m, D, stats)
        stats["expansion_orbits"] += fixed // stab
    tot.update(stats)
    print("certified core", no, "of", len(graphs), dict(stats),
          "cumulative_seconds", round(monotonic()-start, 1), flush=True)
print("COMPLETE b=10", len(graphs), dict(tot), flush=True)
```
