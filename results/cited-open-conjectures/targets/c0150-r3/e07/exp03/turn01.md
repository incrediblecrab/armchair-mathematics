```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import comb
import networkx as nx
from sympy import isprime, primitive_root

points = ((998244353, 3), (167772161, 7))
words = sorted(set(permutations((0, 0, 1, 1, 2, 2))))
cores, reps = [], []
for K in nx.nonisomorphic_trees(7):
    if max(dict(K.degree()).values()) > 4:
        continue
    E = tuple(sorted(tuple(sorted(e)) for e in K.edges()))
    edges = [frozenset(e) for e in E]
    autos = [tuple(edges.index(frozenset((a[u], a[v]))) for u, v in E)
             for a in nx.isomorphism.GraphMatcher(K, K).isomorphisms_iter()]
    ci = len(cores)
    cores.append(E)
    for w in words:
        if w == min(tuple(w[i] for i in perm) for perm in autos):
            reps.append((ci, w))
    print("core", ci, E, "orbits", sum(c == ci for c, _ in reps))
print("eligible cores, raw assignments, orbits per L:", len(cores), len(cores)*len(words), len(reps))

children, sizes, interned = [], [], {}
def intern(ch):
    ch = tuple(sorted(ch))
    if ch not in interned:
        interned[ch] = len(children)
        children.append(ch)
        sizes.append(1 + sum(sizes[i] for i in ch))
    return interned[ch]

def expand(ci, w, L):
    G = [[] for _ in range(7)]
    deg = [0]*7
    def add(u, v):
        G[u].append(v)
        G[v].append(u)
    def extend(u, k):
        for _ in range(k):
            v = len(G)
            G.append([])
            add(u, v)
            u = v
        return u
    for (u, v), d in zip(cores[ci], w):
        deg[u] += 1
        deg[v] += 1
        add(extend(u, L+d-1), v)
    for u, d in enumerate(deg):
        for _ in range(4-d):
            extend(u, L)
    n = len(G)
    assert n == 22*L+7 and Counter(map(len, G)) == {1:16, 2:n-23, 4:7}
    order, parent = [0], [-1]*n
    for u in order:
        for v in G[u]:
            if v != parent[u]:
                order.append(v)
                parent[v] = u
    sz = [1]*n
    for u in reversed(order[1:]):
        sz[parent[u]] += sz[u]
    root = next(u for u in order
                if max([n-sz[u]]+[sz[v] for v in G[u] if v != parent[u]]) <= n//2)
    def visit(u, prev):
        return intern(visit(v, u) for v in G[u] if v != prev)
    return visit(root, -1)

def evaluator(n, p, q, pole=0):
    inv = [0]
    D = 1
    for k in range(1, n+1):
        den = (1-pow(q, k, p)) % p
        assert (den == 0) == (k == pole)
        inv.append(pow(den, -1, p) if den else None)
        D = D*den % p
    @cache
    def poly(t):
        # Coefficients from z^1 onward; F_v=z product_w(S_w-F_w).
        a = [1]
        for c in children[t]:
            b = poly(c)
            sc = total(c)
            h = [x*sc for x in a] + [0]*len(b)
            for i, x in enumerate(a):
                for j, y in enumerate(b, i+1):
                    h[j] -= x*y
            a = [x % p for x in h]
        return a
    @cache
    def total(t):
        assert not pole or sizes[t] < pole
        return sum(x*inv[k] for k, x in enumerate(poly(t), 1)) % p
    return (lambda t: poly(t)[pole-1]) if pole else total, D

@cache
def root_point(r):
    p = ((100_000_000+r-1)//r)*r+1
    while not isprime(p):
        p += r
    q = pow(int(primitive_root(p)), (p-1)//r, p)
    return p, q

def discr(vals, p):
    prod = 1
    for i, x in enumerate(vals):
        for y in vals[:i]:
            prod = prod*(x-y) % p
    return prod*prod % p

def pair_in(groups, cross):
    for g in groups:
        for j in g[1:]:
            if not cross or reps[g[0]][0] != reps[j][0]:
                return (g[0], j)
    return None

for L in (2, 3, 4, 5):
    n = 22*L+7
    ids = [expand(ci, w, L) for ci, w in reps]
    assert len(set(ids)) == len(reps)
    values = []
    for p, q in points:
        f, D = evaluator(n, p, q)
        vals = [f(t) for t in ids]
        values.append(vals)
        print("ordinary L,n,p,q,D,distinct,discriminant:",
              L, n, p, q, D, len(set(vals)), discr(vals, p))
    tied = defaultdict(list)
    for i, key in enumerate(zip(*values)):
        tied[key].append(i)
    print("same-order pairs, both-point ties:", comb(len(ids), 2),
          [(reps[g[0]], reps[j]) for g in tied.values() for j in g[1:]])

    groups = [list(range(len(ids)))]
    profile, last = [], {}
    for s in range((n-1)//2+1):
        r = n-s
        p, q = root_point(r)
        f, _ = evaluator(n, p, q, r)
        new, vals = [], {}
        for g in groups:
            buckets = defaultdict(list)
            for i in g:
                vals[i] = f(ids[i])
                buckets[vals[i]].append(i)
            new.extend(b for b in buckets.values() if len(b) > 1)
        if s <= 3*L:
            assert len(new) == 1 and len(new[0]) == len(ids)
        if s == 3*L+1:
            by_leaves = defaultdict(set)
            for i, (ci, _) in enumerate(reps):
                leaves = sum(d == 1 for d in Counter(v for e in cores[ci] for v in e).values())
                by_leaves[leaves].add(vals[i])
            assert all(len(a) == 1 for a in by_leaves.values())
            print("s=3L+1, p,q, normalized residue by core leaf count:",
                  p, q, {k:next(iter(v)) for k,v in sorted(by_leaves.items())})
        before = sum(comb(len(g), 2) for g in groups)
        after = sum(comb(len(g), 2) for g in new)
        if before != after:
            profile.append((s, after))
        for cross in (False, True):
            pair = pair_in(groups, cross)
            if pair and not pair_in(new, cross):
                i, j = pair
                last[cross] = (s, r, p, q, vals[i], vals[j], i, j)
        groups = new
        if not groups:
            break
    print("L", L, "pole prefix (omitted vertices, remaining tied pairs) at each change:", profile)
    for cross in (False, True):
        pair = pair_in(groups, cross)
        if pair:
            i, j = pair
            print("still tied at all tested large poles; cross required:", cross)
        else:
            s, r, p, q, a, b, i, j = last[cross]
            print("last modular pole split; cross required; s,r,p,q,residues:",
                  cross, s, r, p, q, a, b)
        print("representatives (core, edge offsets), ordinary differences:",
              reps[i], reps[j], [(v[i]-v[j]) % p0 for v,(p0,_) in zip(values, points)])
```

