```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, permutations
from math import lcm
from shutil import which
from time import monotonic

import networkx as nx
import numpy as np
from pysat.solvers import Minisat22
from scipy.optimize import linprog

start = monotonic()
print("Local generators:", {s: bool(which(s)) for s in ("plantri", "g++")}, flush=True)

def edge(a, b):
    return (a, b) if a < b else (b, a)

def face(*vs):
    return tuple(sorted(vs))

def triangulation_data(F):
    n = max(max(t) for t in F) + 1
    opposite = [dict() for _ in range(n)]
    for a, b, c in F:
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            opposite[i][j] = opposite[i].get(j, 0) + k
            opposite[j][i] = opposite[j].get(i, 0) + k
    deg = [len(row) for row in opposite]
    roots = [r for t in F for r in permutations(t)]
    sig = min(tuple(deg[i] for i in r) for r in roots)
    best, orders = None, []
    for a, b, c in roots:
        if (deg[a], deg[b], deg[c]) != sig:
            continue
        order, corners = [a], [(b, c)]
        rank = [-1] * n
        rank[a] = 0
        code = []
        for v, (p, q) in zip(order, corners):
            row = 0
            for _ in range(deg[v]):
                if rank[p] < 0:
                    rank[p] = len(order)
                    order.append(p)
                    corners.append((v, q))
                row |= 1 << rank[p]
                p, q = q, opposite[v][q] - p
            code.append(row)
        assert len(code) == n
        code = tuple(code)
        if best is None or code < best:
            best, orders = code, [order]
        elif code == best:
            orders.append(order)
    return best, orders, opposite

def triangulations(n):
    # Diagonal flips connect the simple spherical triangulations of fixed order.
    seed = frozenset(face(apex, 2+i, 2+(i+1) % (n-2))
                     for apex in (0, 1) for i in range(n-2))
    cache = {seed}
    code, orders, opp = triangulation_data(seed)
    seen = {code}
    queue = deque([(seed, orders, opp)])
    while queue:
        F, orders, opp = queue.popleft()
        yield F, orders, opp
        for a, b, c in F:
            for i, j, k in ((a, b, c), (a, c, b), (b, c, a)):
                h = opp[i][j] - k
                if k >= h or h in opp[k]:
                    continue
                FF = (F - {face(i,j,k), face(i,j,h)}) | {face(i,k,h), face(j,k,h)}
                if FF in cache:
                    continue
                cache.add(FF)
                code, oo, ot = triangulation_data(FF)
                if code not in seen:
                    seen.add(code)
                    queue.append((FF, oo, ot))

def expansions(F, orders, opp, d):
    n = len(opp)
    if 2*d > 2*n + sum(len(row) == 3 for row in opp):
        return
    facets = sorted(F)
    ee = sorted((i, j) for i in range(n) for j in opp[i] if i < j)
    num = {e:i for i,e in enumerate(ee)}
    primal = [tuple(i for i,t in enumerate(facets) if a in t and b in t) for a,b in ee]
    assert all(len(e) == 2 for e in primal)
    order, placed = [], set()
    while len(order) < n:
        v = max(set(range(n)) - placed,
                key=lambda v: (len(placed.intersection(opp[v])), len(opp[v]), -v))
        order.append(v)
        placed.add(v)
    tables, caps = [], []
    old = 0
    for v in order:
        bit = {w: 1 << num[edge(v,w)] for w in opp[v]}
        incident = sum(bit.values())
        pats = [(b, 0) for b in bit.values()] + [(0, b) for b in bit.values()]
        pats += [(bit[a] | bit[b], 0) for a,b in combinations(bit, 2)
                 if face(v,a,b) in F]
        if len(bit) == 3:
            pats.append((incident, 0))
        else:
            pats.append((0, 0))
        shared = incident & old
        tab = defaultdict(list)
        for s, t in pats:
            tab[s & shared, t & shared].append((s, t, s.bit_count()+2*t.bit_count()))
        tables.append((shared, tab))
        caps.append(3 if len(bit) == 3 else 2)
        old |= incident
    cap = [sum(caps[i:]) for i in range(n+1)]
    autos = []
    for oo in orders[1:]:
        perm = dict(zip(orders[0], oo))
        autos.append([1 << num[edge(perm[a],perm[b])] for a,b in ee])
    seen = set()

    def image(z, perm):
        out = 0
        while z:
            b = z & -z
            out |= perm[b.bit_length()-1]
            z ^= b
        return out

    def rec(i, s, t, need):
        if not 0 <= need <= cap[i]:
            return
        if i == n:
            if (s, t) in seen:
                return
            for perm in autos:
                seen.add((image(s,perm), image(t,perm)))
            yield s, t
            return
        shared, tab = tables[i]
        for a,b,k in tab.get((s & shared, t & shared), ()):
            yield from rec(i+1, s|a, t|b, need-k)
    for s,t in rec(0,0,0,2*d):
        E, new = [], len(F)
        for i,(a,b) in enumerate(primal):
            k = ((s >> i) & 1) + 2*((t >> i) & 1)
            path = [a, *range(new,new+k), b]
            new += k
            E.extend(zip(path,path[1:]))
        assert new == 26
        yield E

def maximal_masks(vertices, edges):
    H = nx.Graph()
    H.add_nodes_from(vertices)
    H.add_edges_from(edges)
    return [sum(1 << v for v in C) for C in nx.find_cliques(nx.complement(H))]

def separator(E):
    masks = maximal_masks(range(26), E)
    A = [[(m >> i) & 1 for i in range(26)] + [-1] for m in masks]
    res = linprog([0]*26 + [1], A_ub=A, b_ub=np.zeros(len(A)),
                  A_eq=[[1]*26 + [0]], b_eq=[1], method="highs")
    assert res.success
    ws = [Fraction(float(a)).limit_denominator(10**6) for a in res.x[:-1]]
    den = lcm(*(w.denominator for w in ws))
    w = [int(a*den) for a in ws]
    M = max(sum(w[i] for i in range(26) if m >> i & 1) for m in masks)
    if min(w) >= 0 and 8*M < 3*sum(w):
        print("STRICT SEPARATOR", "edges", E, "weights", w, "W", sum(w), "M", M, flush=True)
        return True
    return False

def verify(E, x, u, v, dist):
    assert all(z >= 0 and not (m >> x & 1) for m,z in dist)
    assert sum(z for m,z in dist) == 1
    for m,z in dist:
        assert all(not ((m >> a & 1) and (m >> b & 1)) for a,b in E)
    assert all(sum(z for m,z in dist if m >> i & 1) == Fraction(3,8)
               for i in range(26) if i != x)
    p = sum(z for m,z in dist if m >> u & m >> v & 1)
    avail = sum(z for m,z in dist if not (m & ((1 << u) | (1 << v))))
    assert avail == Fraction(1,4) + p
    if avail >= Fraction(3,8):
        # Split eligible atoms, assigning exactly 3/8 total mass to x.
        left = Fraction(3,8)
        full = Counter()
        for m,z in dist:
            take = min(z,left) if not (m & ((1 << u) | (1 << v))) else 0
            full[m] += z-take
            full[m | (1 << x)] += take
            left -= take
        assert left == 0
        assert all(sum(z for m,z in full.items() if m >> i & 1) == Fraction(3,8)
                   for i in range(26))
        assert all(not z or all(not (m >> a & m >> b & 1) for a,b in E)
                   for m,z in full.items())
    return p

def exact_lp(E, x, u, v):
    core = [i for i in range(26) if i != x]
    Ec = [(a,b) for a,b in E if x not in (a,b)]
    rest = [i for i in core if i not in (u,v)]
    cols = []
    for U in (0,1):
        for V in (0,1):
            fixed = ({u} if U else set()) | ({v} if V else set())
            allowed = set(rest) - {z for a,b in Ec for y,z in ((a,b),(b,a)) if y in fixed}
            part = maximal_masks(allowed, [(a,b) for a,b in Ec if a in allowed and b in allowed])
            cols += [m | (U << u) | (V << v) for m in (part or [0])]
    bit = lambda m,i: (m >> i) & 1
    A = np.array([[bit(m,i) for m in cols] for i in rest], dtype=int)
    B = np.array([[1]*len(cols), [bit(m,u) for m in cols], [bit(m,v) for m in cols]])
    c = np.array([-bit(m,u)*bit(m,v) for m in cols])
    res = linprog(c, A_ub=-A, b_ub=[-3/8]*len(rest), A_eq=B,
                  b_eq=[1,3/8,3/8], method="highs")
    if not res.success:
        return None
    rat = lambda a: Fraction(float(a)).limit_denominator(10**6)
    dist = Counter({m:rat(z) for m,z in zip(cols,res.x) if z > 0})
    for i in rest:
        extra = sum(z for m,z in dist.items() if bit(m,i)) - Fraction(3,8)
        assert extra >= 0
        for m,z in list(dist.items()):
            if extra and bit(m,i):
                take = min(extra,z)
                dist[m] -= take
                dist[m ^ (1 << i)] += take
                extra -= take
    dist = [(m,z) for m,z in dist.items() if z]
    p = verify(E,x,u,v,dist)
    y = [rat(z) for z in res.ineqlin.marginals]
    h = [rat(z) for z in res.eqlin.marginals]
    assert all(z <= 0 for z in y)
    assert all(h[0] + bit(m,u)*h[1] + bit(m,v)*h[2]
               - sum(y[j] for j,i in enumerate(rest) if bit(m,i)) <= ci
               for m,ci in zip(cols,c.tolist()))
    assert h[0] + Fraction(3,8)*(h[1]+h[2]-sum(y)) == -p
    return p, dist, "rational LP"

var = lambda i,c: 1 + 8*i + c
vertex_clauses = [[[var(i,c) for c in C] for C in combinations(range(8),6)]
                  for i in range(26)]
def test(E, k):
    adj = [set() for _ in range(26)]
    for a,b in E:
        adj[a].add(b)
        adj[b].add(a)
    assert all(len(adj[i]) == (3 if i < k else 2) for i in range(26))
    assert all(not (adj[a] & adj[b]) for a,b in E)
    x = k
    u,v = sorted(adj[x])
    path = next(((a,b) for a in adj[u]-{x} for b in adj[v]-{x} if b in adj[a]), None)
    # A three-edge alternate path caps p at 1-3/8-3/8; otherwise use p <= 3/8.
    ub = 2 if path else 3
    cnf = [cl for i in range(26) if i != x for cl in vertex_clauses[i]]
    cnf.extend([-var(a,c),-var(b,c)] for a,b in E if x not in (a,b) for c in range(8))
    for i,colors in ((u,{0,1,2}), (v,{0,1,2} if ub == 3 else {0,1,3})):
        cnf.extend([[var(i,c) if c in colors else -var(i,c)] for c in range(8)])
    with Minisat22(bootstrap_with=cnf) as sat:
        sat.conf_budget(3000)
        if sat.solve_limited():
            model = set(sat.get_model())
            masks = [0]*8
            for i in range(26):
                if i != x:
                    colors = [c for c in range(8) if var(i,c) in model]
                    assert len(colors) >= 3
                    for c in colors[:3]:
                        masks[c] |= 1 << i
            dist = [(m,Fraction(1,8)) for m in masks]
            p = verify(E,x,u,v,dist)
            assert p == Fraction(ub,8)
            return p,dist,("path",u,*path,v) if path else ("marginal",u)
    return exact_lp(E,x,u,v)

for d, expected in ((12,50),(10,233)):
    kernels = list(triangulations(15-d//2))
    assert len(kernels) == expected, len(kernels)
    print("d =",d,"complete kernel count",len(kernels),flush=True)
    tested = complete_kernels = 0
    hist = Counter()
    for F,orders,opp in kernels:
        for E in expansions(F,orders,opp,d):
            if monotonic()-start > 268:
                print("TIME BOUND",d,"completed kernels",complete_kernels,"certified graphs",
                      tested,"optima",dict(hist),flush=True)
                raise SystemExit
            result = test(E,26-d)
            if result is None or result[0] < Fraction(1,8):
                if not separator(E):
                    print("UNRESOLVED (not a counterexample)",E,flush=True)
                raise SystemExit
            p,dist,upper = result
            if p not in hist:
                print("EXAMPLE",d,"edges",E,"x",26-d,"p",str(p),"upper",upper,
                      "core (hex mask, mass)",[(hex(m),str(z)) for m,z in dist],flush=True)
            hist[p] += 1
            tested += 1
        complete_kernels += 1
    print("COMPLETE",d,"kernels",complete_kernels,"graphs",tested,
          "exact overlap optima",{str(p):n for p,n in hist.items()},
          "seconds",round(monotonic()-start,1),flush=True)
```
