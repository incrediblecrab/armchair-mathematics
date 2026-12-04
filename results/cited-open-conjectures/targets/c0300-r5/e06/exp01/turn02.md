```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
import warnings
import networkx as nx
import numpy as np
from scipy.optimize import linprog

warnings.filterwarnings("ignore", message="The hashes produced for graphs*")

def graph(n, edges):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from(edges)
    return g

T = [(0,4),(4,5),(5,1),(2,6),(6,7),(7,3)] + [
    (i,j) for i in (0,1) for j in (2,3)]
tile = graph(8,T)
ring = graph(16, [(i,(i+1)%8) for i in range(8)] +
                  [(i,8+i) for i in range(8)] +
                  [(8+i,8+(i+2)%8) for i in range(8)])

def mask(vertices):
    return sum(1 << v for v in vertices)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def adjacency(g):
    return [mask(g[v]) for v in range(len(g))]

def independent(s, adj):
    return all(not (adj[v] & s) for v in bits(s))

def maximum_rows(g):
    a = adjacency(g)
    for k in range(len(g),-1,-1):
        rows = [s for c in combinations(range(len(g)),k)
                if independent(s := mask(c), a)]
        if rows:
            return rows

tr = maximum_rows(tile)
rr = maximum_rows(ring)
assert len(tr) == 12 and len(rr) == 52
assert tr[0].bit_count() == 3 and rr[0].bit_count() == 6

def matrix(rows,n):
    return np.array([[1]*len(rows)] +
                    [[(s >> v) & 1 for s in rows] for v in range(n)],
                    dtype=np.int8)

def law(rows,n):
    if not rows:
        return None
    A = matrix(rows,n)
    b = [1] + [3/8]*n
    sol = linprog(np.zeros(len(rows)), A_eq=A, b_eq=b, method="highs-ds")
    if sol.status == 2:
        return None
    assert sol.success, sol.message
    support = np.flatnonzero(sol.x > 1e-10)
    p = [Fraction(float(sol.x[i])).limit_denominator(10**7) for i in support]
    def verified(p):
        return (all(x >= 0 for x in p) and sum(p) == 1 and
                all(sum(x for i,x in zip(support,p) if rows[i] >> v & 1)
                    == Fraction(3,8) for v in range(n)))
    if not verified(p):
        import sympy as sp
        a = sp.Matrix(A[:,support].tolist())
        x, free = a.gauss_jordan_solve(sp.Matrix([1]+[sp.Rational(3,8)]*n))
        assert not free.rows
        p = [Fraction(int(z.p),int(z.q)) for z in x]
    assert verified(p)
    return [(rows[i],x) for i,x in zip(support,p) if x]

def mwis(g,w):
    a = adjacency(g)
    @lru_cache(None)
    def solve(s):
        if not s:
            return (0,0)
        v = max(bits(s),key=lambda j:(a[j]&s).bit_count())
        b = 1 << v
        value, row = solve(s & ~(b | a[v]))
        return max(solve(s ^ b), (value+w[v], row|b))
    return solve((1 << len(g))-1)

def failure(g,patches,rows):
    n = len(g)
    if not rows:
        w = [sum(v in f for f in patches) for v in range(n)]
    else:
        maximal = [mask(c) for c in nx.find_cliques(nx.complement(g))]
        A = matrix(maximal,n)[1:].T
        sol = linprog(-np.ones(n), A_ub=A, b_ub=np.ones(len(maximal)),
                      method="highs-ds")
        assert sol.success, sol.message
        q = [Fraction(float(x)).limit_denominator(10**7) for x in sol.x]
        den = lcm(*(x.denominator for x in q))
        w = [int(x*den) for x in q]
        d = gcd(*w)
        w = [x//d for x in w]
    value, row = mwis(g,w)
    assert min(w) >= 0 and independent(row,adjacency(g))
    assert value == sum(w[v] for v in bits(row)) and 8*value < 3*sum(w)
    print("STRICT CERTIFICATE:", "edges", sorted(g.edges()), "patch maps",patches,
          "w",w,"alpha_w",value,"maximizing set",list(bits(row)),
          "8alpha_w",8*value,"3w(V)",3*sum(w), flush=True)
    raise SystemExit

r_law = law(rr,16)
assert r_law is not None
ring_has_tile = nx.isomorphism.GraphMatcher(ring,tile).subgraph_is_monomorphic()
print("Cubic ring: tile subgraph?",ring_has_tile,"exact ring law",r_law,flush=True)
# A connected subcubic union containing the intact cubic ring cannot enlarge it.

# Enumerate the common *edge set* F in the incoming tile, up to tile
# automorphism. At any shared vertex, d_union = d_host + d_tile - d_F.
# Since both input minimum degrees are 2, no shared vertex can be isolated in F.
edge_id = {tuple(sorted(e)):i for i,e in enumerate(T)}
auts = [tuple(edge_id[tuple(sorted((p[u],p[v])))] for u,v in T)
        for p in nx.isomorphism.GraphMatcher(tile,tile).isomorphisms_iter()]
ta = adjacency(tile)
patterns = []
seen = set()
for f in range(1,1 << len(T)):
    if f in seen:
        continue
    seen.update(mask(p[i] for i in bits(f)) for p in auts)
    es = [T[i] for i in bits(f)]
    F = nx.Graph(es)
    Q = tuple(sorted(F))
    deg = dict(F.degree())
    if any(deg[v] < tile.degree(v)-1 for v in Q):
        continue
    common = {v:mask(F[v]) for v in Q}
    cap = {v:3-tile.degree(v)+deg[v] for v in Q}
    shape = "other"
    if nx.is_connected(F) and max(deg.values()) <= 2:
        shape = "cycle" if min(deg.values()) == 2 else "path"
    patterns.append((Q, common, cap, shape))
print("common-edge patterns after necessary degree test:",
      dict(Counter(x[-1] for x in patterns)),flush=True)

def embeddings(g, pat):
    Q, common, cap, shape = pat
    n = len(g)
    a = adjacency(g)
    choices = {v:mask(i for i in g
                      if common[v].bit_count() <= len(g[i]) <= cap[v]) for v in Q}
    if any(not c for c in choices.values()):
        return
    order, earlier = [], 0
    while len(order) < len(Q):
        v = max((u for u in Q if not earlier >> u & 1),
                key=lambda u:((common[u]&earlier).bit_count(),-choices[u].bit_count(),
                              common[u].bit_count(),-u))
        order.append(v)
        earlier |= 1 << v
    f = [-1]*8
    for v in range(8):
        if v not in common:
            f[v] = n
            n += 1
    def rec(k,used):
        if k == len(order):
            yield tuple(f)
            return
        v = order[k]
        m = choices[v] & ~used
        for u in order[:k]:
            if common[v] >> u & 1:
                m &= a[f[u]]
            elif ta[v] >> u & 1:
                m &= ~a[f[u]]
        for j in bits(m):
            f[v] = j
            yield from rec(k+1,used | (1 << j))
    yield from rec(0,0)

def joint_rows(patches):
    rows, covered = {0}, 0
    for f in patches:
        vertices = mask(f)
        shared = vertices & covered
        by_trace = defaultdict(list)
        for s in tr:
            r = mask(f[v] for v in bits(s))
            by_trace[r & shared].append(r)
        rows = {r|s for r in rows for s in by_trace[r & shared]}
        covered |= vertices
    return sorted(rows)

def extend(parents):
    buckets = defaultdict(list)
    for g, patches, pc_parent in parents:
        old_edges = frozenset(tuple(sorted(e)) for e in g.edges())
        labelled = set()
        for pat in patterns:
            pc = pc_parent and pat[-1] != "other"
            for f in embeddings(g,pat):
                edges = old_edges.union(tuple(sorted((f[u],f[v]))) for u,v in T)
                # A contained copy leaves a graph already tested at an earlier depth.
                if edges == old_edges or (edges,pc) in labelled:
                    continue
                labelled.add((edges,pc))
                h = graph(max(len(g),max(f)+1), sorted(edges))
                assert max(dict(h.degree()).values()) <= 3
                if any(nx.triangles(h).values()) or not nx.check_planarity(h)[0]:
                    continue
                key = (len(h),len(edges),nx.weisfeiler_lehman_graph_hash(h))
                for item in buckets[key]:
                    if nx.is_isomorphic(h,item[0]):
                        if pc and not item[2]:
                            item[:] = [h,patches+(f,),True]
                        break
                else:
                    buckets[key].append([h,patches+(f,),pc])
    return [item for b in buckets.values() for item in b]

level = [(tile,(tuple(range(8)),),True)]
for depth in (2,3):
    level = extend(level)
    orders, pc_orders, row_counts, denominators = Counter(),Counter(),Counter(),Counter()
    example = None
    for g,patches,pc in level:
        rows = joint_rows(patches)
        a = adjacency(g)
        assert all(independent(s,a) and all((s & mask(f)).bit_count()==3
                                            for f in patches) for s in rows)
        cert = law(rows,len(g))
        if cert is None:
            failure(g,patches,rows)
        orders[len(g)] += 1
        if pc:
            pc_orders[len(g)] += 1
        row_counts[len(rows)] += 1
        den = lcm(*(x.denominator for _,x in cert))
        denominators[den] += 1
        if example is None or len(rows) < example[0]:
            example = (len(rows),patches,pc,den,[(s,int(x*den)) for s,x in cert])
    print("depth",depth,"distinct proper unions",len(level),
          "order:count",sorted(orders.items()),
          "path/cycle-only construction order:count",sorted(pc_orders.items()),
          "common maximum rows for representative decompositions",sorted(row_counts.items()),
          "exact law denominator counts",sorted(denominators.items()),
          "fewest-row example (count, tile maps, path/cycle, denominator, mask:mass numerator)",
          example,flush=True)
```
