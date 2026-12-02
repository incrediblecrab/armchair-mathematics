```python
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb
import networkx as nx

def edge(u, v):
    return tuple(sorted((u, v)))

def rows(n, E, root):
    adj = [[] for _ in range(n)]
    for u, v in E:
        adj[u].append(v)
        adj[v].append(u)
    out = [set(), set()]
    for m in range(1 << n):
        if not (m >> root & 1):
            continue
        loads = [sum(((m >> u) ^ (m >> v)) & 1 == 0 for v in adj[u])
                 for u in range(n)]
        if max(loads) <= 1:
            out[loads[root]].add(2*m.bit_count() - n)
    return out

A = [(i, j) for i in range(3) for j in range(3, 6) if (i, j) != (0, 3)]
A += [(0, 6), (6, 3)]
B = A + [(u+7, v+7) for u, v in A] + [(14, 6), (14, 13)]
R = [rows(7, A, 6), rows(15, B, 14)]
print("actual black-port rows", R)

def contributions(g, t, left, right):
    return {t + p*d for p in (1, -1) for h in (0, 1) for d in R[g][h]
            if h + (p == t) <= 1 and (p == t)+(left == t)+(right == t) <= 1}

lift = 0
for l, r, a, b in product((1, -1), (1, -1), range(2), range(2)):
    assert any((l == x) <= (l == r) and (r == y) <= (l == r)
               and any(d == -e for d in contributions(a, x, l, y)
                       for e in contributions(b, y, x, r))
               for x, y in product((1, -1), repeat=2))
    lift += 1
print("ordered local two-insertion cases preserving D and not increasing either load", lift)

def weighted(E):
    G = nx.Graph()
    for (u, v), k in Counter(E).items():
        G.add_edge(u, v, k=k)
    return G

match = nx.algorithms.isomorphism.categorical_edge_match("k", 0)
def simple_cubics(n):
    if n < 4:
        return
    E = [(0, 1), (0, 2), (0, 3)]
    d = [0, 2, 2, 2] + [3]*(n-4)
    def visit(i):
        if i == n:
            G = nx.Graph(E)
            if nx.is_connected(G) and not nx.has_bridges(G):
                yield tuple(sorted(E))
            return
        cand = [v for v in range(i+1, n) if d[v]]
        for S in combinations(cand, d[i]):
            for v in S:
                E.append((i, v))
                d[v] -= 1
            yield from visit(i+1)
            for v in S:
                d[v] += 1
                E.pop()
    yield from visit(1)

def kernels():
    prev = []
    for n in (2, 4, 6, 8):
        candidates = list(simple_cubics(n))
        if n == 2:
            candidates.append(((0, 1),)*3)
        for E in prev:
            for i, (u, v) in enumerate(E):
                candidates.append(tuple(sorted(E[:i] + E[i+1:] + (
                    edge(u, n-2), (n-2, n-1), (n-2, n-1), edge(n-1, v)))))
        prev, groups = [], defaultdict(list)
        for E in candidates:
            G = weighted(E)
            sig = (tuple(sorted(Counter(E).values())), sum(nx.triangles(G).values()))
            if any(nx.is_isomorphic(G, H, edge_match=match) for H in groups[sig]):
                continue
            groups[sig].append(G)
            prev.append(E)
            yield n, E
    yield 10, tuple(sorted(edge(u, v) for u, v in nx.petersen_graph().edges()))

def autos(E):
    G = weighted(E)
    buckets = defaultdict(list)
    for i, uv in enumerate(E):
        buckets[uv].append(i)
    for f in nx.algorithms.isomorphism.GraphMatcher(G, G, edge_match=match).isomorphisms_iter():
        src = list(buckets)
        targets = [buckets[edge(f[u], f[v])] for u, v in src]
        for images in product(*(permutations(t) for t in targets)):
            p = [None]*len(E)
            for uv, image in zip(src, images):
                for i, j in zip(buckets[uv], image):
                    p[i] = j
            yield f, p

def cycles(p):
    seen = set()
    k = 0
    for i in range(len(p)):
        if i not in seen:
            k += 1
            while i not in seen:
                seen.add(i)
                i = p[i]
    return k

tot = defaultdict(lambda: [0, 0, 0])
for n, E in kernels():
    group = list(autos(E))
    roots, orbit_total = [], 0
    for r, (u, v) in enumerate(E):
        if r != min(p[r] for _, p in group):
            continue
        roots.append(r)
        stab = []
        for f, p in group:
            if p[r] != r:
                continue
            q = p[:] + [len(E)]
            if f[u] == v:
                q[r], q[-1] = q[-1], q[r]
            stab.append(q)
        s = sum(3**cycles(q) for q in stab)
        assert s % len(stab) == 0
        orbit_total += s // len(stab)
    print(n, ''.join(f'{u}{v}' for u, v in E), "root_indices", roots,
          "ternary_orbits", orbit_total)
    t = tot[n]
    for i, x in enumerate((1, len(roots), orbit_total)):
        t[i] += x
print("by order: [kernels, edge-root orbits, rooted decoration orbits]", dict(tot))
```
