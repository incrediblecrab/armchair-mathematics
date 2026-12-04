```python
from itertools import combinations
from functools import lru_cache
from math import comb
import networkx as nx

D = 1 << 40
orders = (31, 33, 35)

def postorder(n, edges):
    assert len(edges) == n - 1
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    parent = [-2] * n
    parent[0] = -1
    order = [0]
    for u in order:
        for v in adj[u]:
            if parent[v] == -2:
                parent[v] = u
                order.append(v)
    assert len(order) == n
    return tuple((v, parent[v]) for v in reversed(order[1:]))

def certify(n, edges, U=None):
    post = postorder(n, edges)

    @lru_cache(None)
    def above(a):
        # Eliminate leaves in aI-D*A. All pivots exist: a/D is
        # nonintegral rational, hence no induced forest has it as an eigenvalue.
        assert a & 1
        p, q = [a] * n, [1] * n
        neg = 0
        for v, w in post:
            pv, qv = p[v], q[v]
            neg += (pv < 0) != (qv < 0)
            p[w], q[w] = p[w]*pv - ((q[w]*qv) << 80), q[w]*pv
        return neg + ((p[0] < 0) != (q[0] < 0))

    def bracket(rank):
        lo, hi = -n*(D//2), n*(D//2)
        while hi - lo > 1:
            mid = (lo + hi)//2
            if above(2*mid + 1) >= rank:
                lo = mid
            else:
                hi = mid
        return (2*lo + 1, 2*hi + 1)

    b, r = bracket(2), bracket(1)
    screen = None if U is None else (above(b[1]), above(b[1] + U))
    above.cache_clear()
    return b, r, screen

def comet(n, k):
    ell = n - 2*k
    return ([(v, v+1) for v in range(ell-1)] +
            [(0, ell+j) for j in range(k)] +
            [(ell-1, ell+k+j) for j in range(k)])

def expanded(E, deg, weights):
    edges = []
    nxt = 9
    for (u, v), s in zip(E, weights):
        for _ in range(s):
            edges.append((u, nxt))
            u, nxt = nxt, nxt+1
        edges.append((u, v))
    for u, d in enumerate(deg):
        for _ in range(3-d):
            edges.append((u, nxt))
            nxt += 1
    assert nxt == 20 + sum(weights)
    return edges

skeletons = []
for S in nx.nonisomorphic_trees(9):
    deg = tuple(S.degree(v) for v in range(9))
    if max(deg) != 3:  # excludes P9 and precisely the inadmissible higher degrees
        continue
    E = tuple(sorted(tuple(sorted(e)) for e in S.edges()))
    index = {e:i for i,e in enumerate(E)}
    perms = {tuple(index[tuple(sorted((f[u], f[v])))] for u,v in E)
             for f in nx.isomorphism.GraphMatcher(S, S).isomorphisms_iter()}
    triples = set()
    for a,b in combinations([v for v in S if deg[v] == 1], 2):
        path = nx.shortest_path(S, a, b)
        ids = [index[tuple(sorted(e))] for e in zip(path, path[1:])]
        for tri in combinations(ids, 3):
            if len({v for i in tri for v in E[i]}) == 6:
                triples.add(tuple(sorted(tri)))
    skeletons.append((E, deg, perms, sorted(triples)))

print("D =", D, "nonpath cores =", len(skeletons),
      "cores with admissible triples =", sum(bool(s[3]) for s in skeletons),
      flush=True)

for n in orders:
    comets = []
    for k in range((n-2)//2 + 1):
        b, r, _ = certify(n, comet(n,k))
        comets.append((r[0]-b[1], r[1]-b[0], k, b, r))
    _, U, k, cb, cr = min(comets, key=lambda x:x[1])
    print("n =", n, "comparator (k,ell) =", (k,n-2*k),
          "D*lambda2, D*lambda1 brackets =", cb, cr, "D*upper_gap =", U,
          flush=True)

    raw = 0
    rows, survivors = [], []
    m = n-20
    for E, deg, perms, triples in skeletons:
        seen = set()
        for i,j,h in triples:
            for x in range(2, m-3):
                for y in range(2, m-x-1):
                    w = [0]*8
                    w[i], w[j], w[h] = x, y, m-x-y
                    w = tuple(w)
                    raw += 1
                    if w in seen:
                        continue
                    # Suppress degree-two vertices and delete leaves to recover
                    # S uniquely; remaining equivalences are exactly Aut(S).
                    seen.update(tuple(w[a] for a in perm) for perm in perms)
                    b, r, screen = certify(n, expanded(E, deg, w), U)
                    row = (r[0]-b[1], r[1]-b[0], E, w, b, r)
                    rows.append(row)
                    if screen != (1,1):
                        survivors.append((row, screen))
        assert len(seen) == len(triples)*comb(m-4,2)

    lower = min(row[0] for row in rows)
    upper = min(row[1] for row in rows)
    contenders = [row for row in rows if row[0] < upper]
    print("raw =", raw, "distinct =", len(rows),
          "inertia (1,1) =", len(rows)-len(survivors),
          "not rejected =", len(survivors))
    print("D*family_min_gap strictly in", (lower,upper),
          "family_min/comparator_gap >", f"{lower}/{U}",
          "possible family minimizers =", len(contenders))
    for row in contenders:
        print("family minimum contender (gap bounds, skeleton edges, "
              "subdivision vector, lambda2 bracket, lambda1 bracket):", row)
    for row, screen in survivors:
        print("SURVIVOR", row, "inertias =", screen,
              "beats every comet certified =", row[1] < min(c[0] for c in comets))
    if survivors:
        print("all comet certificates (gap bounds,k,lambda2,lambda1):", comets)
    print(flush=True)
```
