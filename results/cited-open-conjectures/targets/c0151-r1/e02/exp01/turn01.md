```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import isqrt
import networkx as nx
import sympy as sp

# Vertex labels for the five fixed cells are 0,...,4. Extra labels are
# signed masks: bit j denotes adjacency to fixed vertex j.
C = nx.cycle_graph(5)
base = [sum(1 << j for j in C[i]) for i in range(5)]
def form(b, c):  # 2 b^T C^{-1} c
    return sum(1 if (i == j or C.has_edge(i, j)) else -1
               for i in range(5) if b >> i & 1
               for j in range(5) if c >> j & 1)
d = {b: form(b, b) for b in range(32)}
assert {b for b in d if d[b] == 0} == {0, *base}
extra = [s*b for b in range(1, 32) if d[b] > 0 for s in (1, -1)]
def product(a, b):
    p = d[abs(a)] * d[abs(b)]
    r = isqrt(p)
    if r*r != p:
        return None
    h = form(abs(a), abs(b)) - (r if a*b > 0 else -r)
    return h//2 if h in (0, 2) else None

K = nx.Graph()
K.add_nodes_from(extra)
for a, b in combinations(extra, 2):
    if product(a, b) is not None:
        K.add_edge(a, b)

def support(S):
    G = C.copy()
    # Disjoint label spaces even for a signed mask of magnitude 1,...,4.
    for a in S:
        G.add_node((a,))
        G.add_edges_from(((a,), j) for j in range(5) if abs(a) >> j & 1)
    G.add_edges_from(((a,), (b,)) for a, b in combinations(S, 2)
                     if product(a, b) == 1)
    return G

actions = []
for k in range(5):
    for direction in (1, -1):
        for flip in (1, -1):
            actions.append({a: flip * (1 if a > 0 else -1) *
                            sum(1 << ((k + direction*j) % 5)
                                for j in range(5) if abs(a) >> j & 1)
                            for a in extra})
@lru_cache(None)
def canon(S):
    return min(tuple(sorted(f[a] for a in S)) for f in actions)

max_raw = list(nx.find_cliques(K))
full = sorted({canon(tuple(sorted(s))) for s in max_raw})
print("2d histogram (all 32 masks):", sorted(Counter(d.values()).items()))
print("maximal compatible supports: labelled", len(max_raw),
      "orbits by total size", sorted(Counter(5+len(s) for s in full).items()))

# Enumerate maximal K4-free supports, not just maximal compatible supports
# that happen to be K4-free. A K4 must lose at least one of its extra cells.
def obstructions(G):
    out = set()
    for c in nx.enumerate_all_cliques(G):
        if len(c) > 4:
            break
        if len(c) == 4:
            out.add(frozenset(v[0] for v in c if isinstance(v, tuple)))
    return sorted(out, key=lambda x: (len(x), sorted(x)))

leaves = set()
for S in full:
    bad = obstructions(support(S))
    seen = set()
    def descend(R):
        if R in seen:
            return
        seen.add(R)
        B = next((b for b in bad if b <= R), None)
        if B is None:
            leaves.add(canon(tuple(sorted(R))))
        else:
            for a in B:
                descend(R - {a})
    descend(frozenset(S))

def maximal3(S):
    R = set(S)
    G = support(S)
    for a in extra:
        if a in R or any(not K.has_edge(a, b) for b in R):
            continue
        N = [j for j in range(5) if abs(a) >> j & 1]
        N += [(b,) for b in R if product(a, b) == 1]
        if not any(all(G.has_edge(u, v) for u, v in combinations(t, 2))
                   for t in combinations(N, 3)):
            return False
    return True
max3 = sorted(s for s in leaves if maximal3(s))

def colorable3(G):
    colors = {0: 0, 1: 1}
    def dfs():
        if len(colors) == len(G):
            return True
        avail = {v: {0,1,2} - {colors[u] for u in G[v] if u in colors}
                 for v in G if v not in colors}
        v = min(avail, key=lambda v: (len(avail[v]), -G.degree(v)))
        for c in avail[v]:
            colors[v] = c
            if dfs():
                return True
            del colors[v]
        return False
    return dfs()

def key(G):
    return (len(G), G.number_of_edges(), tuple(sorted(dict(G.degree()).values())))
groups = {}
for S in max3:
    G = support(S)
    bucket = groups.setdefault(key(G), [])
    for s, H, count in bucket:
        if nx.is_isomorphic(G, H):
            count[0] += 1
            break
    else:
        bucket.append((S, G, [1]))
reps = [item for bucket in groups.values() for item in bucket]
print("maximal K4-free: rooted orbits", len(max3), "unrooted isomorphism types", len(reps))
tough = []
for S, G, count in reps:
    if colorable3(G):
        status = "3-colorable"
    elif not nx.is_connected(nx.complement(G)):
        status = "join"
    else:
        status = "non-3-colorable nonjoin"
        tough.append(S)
    print("template", S, "n,m", len(G), G.number_of_edges(),
          "rooted orbits", count[0], status)

# Exact positive-energy test on every unweighted maximal K4-free template.
# Only the six nonzero roots are retained; intervals and bounds are rational.
x = sp.Symbol('x')
scores = []
for S, G, _ in reps:
    A = sp.Matrix(nx.to_numpy_array(G, dtype=int).tolist())
    p = sp.Poly(A.charpoly(x).as_expr(), x).exquo(sp.Poly(x**(len(G)-6), x))
    assert p.degree() == 6 and p.eval(0) != 0
    omega = max(map(len, nx.find_cliques(G)))
    B = sp.Rational((omega-1)*len(G), omega)**2
    eps = sp.Rational(1, 10**8)
    while True:
        roots = p.intervals(eps=eps)
        pos = [(l, h, k) for (l, h), k in roots if l > 0]
        if sum(k for l, h, k in pos) == 3:
            L = sum(k*l*l for l,h,k in pos) - B
            U = sum(k*h*h for l,h,k in pos) - B
            if U < 0 or L > 0 or L == U:
                break
        eps /= 100
    scores.append((U/len(G)**2, L/len(G)**2, S, omega, p.as_expr()))
    if L > 0:
        print("COUNTEREXAMPLE:", S, omega, p.as_expr(), roots, L, U)
if scores:
    print("largest unit-weight normalized deficit interval (upper, lower, support, omega, polynomial):",
          max(scores, key=lambda row: row[0]))
print("nonjoin non-3-colorable representatives:", tough)
```
