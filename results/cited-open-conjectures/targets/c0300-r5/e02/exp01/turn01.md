```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import lcm
import warnings
import networkx as nx
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

warnings.filterwarnings("ignore", category=OptimizeWarning, message="Unrecognized options.*")

# Enumerate sphere triangulations by inverse edge contraction. Splitting v
# transfers a consecutive, nonempty proper arc of its link to a new vertex.
def triang_graph(faces):
    g = nx.Graph()
    for f in faces:
        g.add_edges_from(combinations(f, 2))
    return g

def splits(faces, g, w):
    for v in sorted(g):
        star = [f for f in faces if v in f]
        link = defaultdict(list)
        for f in star:
            a, b = [u for u in f if u != v]
            link[a].append(b)
            link[b].append(a)
        ring = [min(link)]
        ring.append(min(link[ring[0]]))
        while len(ring) < len(link):
            ring.append(next(u for u in link[ring[-1]] if u != ring[-2]))
        for i, j in combinations(range(len(ring)), 2):
            new = set(faces)
            for k in range(i, j):
                a, b = ring[k:k+2]
                new.remove(tuple(sorted((v, a, b))))
                new.add(tuple(sorted((w, a, b))))
            for k in (i, j):
                new.add(tuple(sorted((v, w, ring[k]))))
            yield tuple(sorted(new))

def signature(g):
    d = dict(g.degree())
    return tuple(sorted((d[v], tuple(sorted(d[u] for u in g[v]))) for v in g))

def dual(faces):
    g = nx.empty_graph(len(faces))
    sides = defaultdict(list)
    for i, f in enumerate(sorted(faces)):
        for edge in combinations(f, 2):
            sides[edge].append(i)
    for pair in sides.values():
        assert len(pair) == 2
        g.add_edge(*pair)
    return g

def g6(g):
    return nx.to_graph6_bytes(g, header=False).decode().strip()

tet = tuple(combinations(range(4), 3))
level = [(tet, triang_graph(tet))]
parents = []
for k in range(5, 11):
    by_sig = defaultdict(list)
    for faces, g in level:
        for fs in splits(faces, g, k-1):
            h = triang_graph(fs)
            bucket = by_sig[signature(h)]
            if not any(nx.is_isomorphic(h, old) for _, old in bucket):
                bucket.append((fs, h))
    level = [entry for bucket in by_sig.values() for entry in bucket]
    assert len(level) == {5:1, 6:2, 7:5, 8:14, 9:50, 10:233}[k]
    gs = []
    for fs, h in level:
        g = dual(fs)
        if len(g) < 8 or any(nx.triangles(g).values()):
            continue
        assert set(dict(g.degree()).values()) == {3}
        assert nx.check_planarity(g)[0] and nx.node_connectivity(g) == 3
        gs.append(g)
    parents.extend(sorted(gs, key=g6))
    print("dual order", k, "triangulations", len(level), "eligible parents", len(gs), flush=True)
print("parent graph6 catalogue:", [g6(g) for g in parents], flush=True)

def integerize(values):
    q = [F(float(x)).limit_denominator(10**6) for x in values]
    d = lcm(*(x.denominator for x in q))
    return np.array([int(x*d) for x in q], dtype=object), d

# HiGHS only proposes certificates. All accepted feasibility/optimality
# comparisons, including every dual column inequality, use Python integers.
def optimum(cost, E, rhs, A, ub):
    r = linprog(cost, A_ub=A, b_ub=ub, A_eq=E, b_eq=rhs,
                bounds=(0, None), method="highs-ds", options={"threads": 1})
    if r.status == 2:
        return None
    assert r.success, r.message
    x, dx = integerize(r.x)
    yz, dy = integerize([*r.eqlin.marginals, *r.ineqlin.marginals])
    y, z = yz[:len(rhs)], yz[len(rhs):]
    assert min(x) >= 0 and np.all(E @ x == rhs.astype(object)*dx)
    assert np.all(A @ x <= ub.astype(object)*dx)
    assert max(z) <= 0 and np.all(E.T @ y + A.T @ z <= cost.astype(object)*dy)
    val = F(int(cost @ x), dx)
    assert val == F(int(rhs @ y + ub @ z), dy)
    return val, x, dx, yz, dy

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def patch_solver(g):
    n = len(g)
    full = (1 << n)-1
    adj = [sum(1 << u for u in g[v]) for v in range(n)]
    comp = [full ^ ((1 << v) | adj[v]) for v in range(n)]

    @lru_cache(None)
    def maximal(allowed):
        out = []
        def visit(r, p, x):
            if not (p | x):
                out.append(r)
                return
            pivot = next(bits(p | x))
            for v in bits(p & ~comp[pivot]):
                bit = 1 << v
                visit(r | bit, p & comp[v], x & comp[v])
                p ^= bit
                x |= bit
        visit(0, allowed, 0)
        return out

    def solve(a, b, c, x, z, drop):
        h = g.copy()
        h.remove_edges_from([(a, x), (c, z)])
        if drop:
            h.remove_edge(b, next(u for u in g[b] if u not in (a, c)))
        if nx.is_bipartite(h):
            return (F(1,8), F(3,8)), ("bipartite", "bipartite")

        ports = (1 << a) | (1 << b) | (1 << c)
        inside = list(bits(full ^ ports))
        masks = []
        for state in (0, 1 << a, 1 << b, 1 << c, (1 << a) | (1 << c)):
            avail = full ^ ports
            for v in bits(state):
                avail &= ~sum(1 << u for u in h[v])
            masks.extend(state | m for m in maximal(avail))
        # Conditional on the exact port state we can enlarge the interior to
        # a maximal independent set, then thin it back to exact marginals.
        M = (np.array(masks)[None, :] >> np.arange(n)[:, None]) & 1
        E = np.vstack((np.ones(len(masks), dtype=int), M[[a, b, c]]))
        rhs = np.array([8, 3, 3, 3])
        A, ub = -M[inside], np.full(len(inside), -3)
        ends, certs = [], []
        for sign in (1, -1):
            cost = sign * M[a] * M[c]
            sol = optimum(cost, E, rhs, A, ub)
            if sol is None:
                # A numerical infeasibility status is not a certificate.
                # Minimize a common interior shortage and certify it instead.
                phase = optimum(np.r_[cost*0, 1], np.c_[E, rhs*0], rhs,
                                np.c_[A, np.full(len(ub), -1)], ub)
                assert phase is not None and phase[0] > 0
                print("INFEASIBLE PATCH", g6(g), (a,b,c,x,z,drop),
                      "shortage in eighths", phase[0], "dual", phase[3:], flush=True)
                raise SystemExit
            val, weights, d, yz, dy = sol
            ends.append(sign*val/8)
            certs.append(([(hex(m), str(F(int(w), 8*d))) for m,w in zip(masks,weights) if w],
                          [str(F(int(w),dy)) for w in yz]))
        assert F(1,8) <= ends[0] <= ends[1] <= F(3,8)
        return tuple(ends), tuple(certs)
    return solve

prism = nx.empty_graph(10)
for v in range(5):
    prism.add_edges_from([(v,(v+1)%5), (5+v,5+(v+1)%5), (v,v+5)])
calibrate = patch_solver(prism)
for drop in (False, True):
    assert calibrate(0,1,2,5,7,drop)[0] == (F(1,8), F(1,4))
print("pentagonal-prism calibration passed for both middle degrees", flush=True)

def normalize(a,b,c,x,z):
    return (a,b,c,x,z) if a<c else (c,b,a,z,x)

counts, orbit_counts, examples = Counter(), Counter(), {}
for g in parents:
    n, name = len(g), g6(g)
    aut = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    solve = patch_solver(g)
    seen, local = set(), Counter()
    # In a cubic plane graph every unordered pair of edges at b is a facial wedge.
    for b in sorted(g):
        for a,c in combinations(sorted(g[b]),2):
            for x in sorted(set(g[a])-{b}):
                for z in sorted(set(g[c])-{b}):
                    desc = (a,b,c,x,z)
                    if desc in seen:
                        continue
                    orbit = {normalize(*(p[v] for v in desc)) for p in aut}
                    seen.update(orbit)
                    for drop in (False, True):
                        ends, certs = solve(*desc, drop)
                        key = (2 if drop else 3, *ends)
                        counts[key] += len(orbit)
                        local[key] += len(orbit)
                        orbit_counts[key] += 1
                        examples.setdefault(key, (name, desc, certs))
    assert len(seen) == 12*n and sum(local.values()) == 24*n
    print("parent", repr(name), "counts",
          [(d,str(l),str(u),cnt) for (d,l,u),cnt in sorted(local.items())], flush=True)

print("classes: (middle degree, lower, upper, labelled patches, parent-orbits)")
for key, cnt in sorted(counts.items()):
    d,l,u = key
    print(d, str(l), str(u), cnt, orbit_counts[key], "example", repr(examples[key][:2]))

pairs = [(i,j) for i in counts for j in counts if min(i[0],j[0]) == 2]
i,j = min(pairs, key=lambda p: p[1][2]-p[0][1])
print("closest directed endpoints: upper(partner) - lower(first) =", j[2]-i[1])
print("minimum intersection width (negative means disjoint) =",
      min(min(k[2],m[2])-max(k[1],m[1]) for k,m in pairs))
print("common lower and upper across ALL patches:",
      max(k[1] for k in counts), min(k[2] for k in counts))
for key, endpoint in ((i,0),(j,1)):
    name, desc, certificates = examples[key]
    print("extreme certificate: parent graph6, (a,b,c,deleted neighbor of a,deleted neighbor of c),",
          "middle degree, endpoint, value =", repr(name), desc, key[0], endpoint, key[1+endpoint])
    print("primal (set bitmask, probability); dual rows [constant,a,b,c,negated interiors in vertex order]:",
          certificates[endpoint])
```
