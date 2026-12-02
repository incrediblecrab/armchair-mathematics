```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, factorial
import networkx as nx

p, q = 998244353, 3
den = [0] + [(1 - pow(q, s, p)) % p for s in range(1, 43)]
inv = [0] + [pow(d, -1, p) for d in den[1:]]
weights = [
    [(-1)**j * comb(k, j) * pow(inv[1], k-j, p) % p for j in range(k+1)]
    for k in range(31)
]

def code(G, u, parent=None):
    return tuple(sorted(code(G, v, u) for v in G[u] if v != parent))

@cache
def rooted_poly(c):
    a = [0, 1]
    for child in c:
        h = rooted_poly(child)
        F = sum(x*y for x, y in zip(h, inv)) % p
        factor = [F] + [-x for x in h[1:]]
        out = [0] * (len(a) + len(h) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(factor):
                out[i+j] += x*y
        a = [x % p for x in out]
    return tuple(a)

def forests(B):
    b = len(B)
    edges = list(nx.bfs_edges(B, 0))
    for mask in range(1 << len(edges)):
        root = list(range(b))
        size = [0] * b
        size[0] = 1
        for i, (u, v) in enumerate(edges):
            if (mask >> i) & 1:
                root[v] = root[u]
            size[root[v]] += 1
        yield (-1)**(mask.bit_count() & 1), root, size

def site_polys(B):
    b = len(B)
    a = [[0] * (b+1) for _ in range(b)]
    for sign, root, size in forests(B):
        w = sign
        for s in size:
            if s:
                w = w * inv[s] % p
        for v, r in enumerate(root):
            s = size[r]
            a[v][s] += w * den[s]  # Remove the marked component's denominator.
    return [tuple(x % p for x in row) for row in a]

def exact_vector(B, u, k):
    n = len(B) + k
    marked = Counter()
    for sign, root, size in forests(B):
        r = root[u]
        rest = tuple(sorted(s for i, s in enumerate(size) if s and i != r))
        marked[size[r], rest] += sign
    terms = Counter()
    for (s, rest), m in marked.items():
        for j in range(k+1):
            parts = tuple(sorted(rest + (s+j,) + (1,)*(k-j)))
            terms[parts] += m * (-1)**j * comb(k, j)

    D = [1]
    for s in range(1, n+1):
        D.extend([0]*s)
        for i in range(len(D)-1, s-1, -1):
            D[i] -= D[i-s]
    vec = [0] * (n*(n-1)//2 + 1)
    for parts, m in terms.items():
        if not m:
            continue
        a = D.copy()
        for s in parts:
            for i in range(s, len(a)):
                a[i] += a[i-s]
            assert not any(a[-s:])
            del a[-s:]
        assert len(a) == len(vec)
        for i, x in enumerate(a):
            vec[i] += m*x
    assert sum(vec) == factorial(n)
    return vec

def verify_tie(B, u, v, k, residue):
    n = len(B) + k
    trees = []
    for site in (u, v):
        T = B.copy()
        T.add_edges_from((site, w) for w in range(len(B), n))
        trees.append(T)
    codes = [min(code(T, w) for w in T) for T in trees]
    vectors = [exact_vector(B, w, k) for w in (u, v)]
    Dval = 1
    for s in range(1, n+1):
        Dval = Dval * den[s] % p
    for a in vectors:
        assert sum(x * pow(q, i, p) for i, x in enumerate(a)) % p == residue * Dval % p
    diff = next(((i, x, y) for i, (x, y) in enumerate(zip(*vectors)) if x != y), None)
    print("RESIDUE TIE:", "base", sorted(B.edges()), "sites", (u, v), "k", k,
          "residue", residue, "distinct unrooted codes", codes[0] != codes[1],
          "first numerator difference", diff, flush=True)
    if diff is None and codes[0] != codes[1]:
        print("COUNTEREXAMPLE:", [sorted(T.edges()) for T in trees],
              "canonical codes", codes, "common D_n F, ascending", vectors[0], flush=True)

for b, expected in [(10, 106), (11, 235), (12, 551)]:
    ks = range(21-b, 31)
    bases = active = raw = distinct = tests = ties = 0
    product = 1
    first_moment = Counter()
    for B in nx.nonisomorphic_trees(b):
        bases += 1
        codes = [code(B, u) for u in range(b)]
        polys = site_polys(B)
        assert polys == [rooted_poly(c) for c in codes]
        M = [[sum(a[s]*inv[s+j] for s in range(1, b+1)) % p for j in range(31)]
             for a in polys]
        assert len({row[0] for row in M}) == 1
        F = [{k: sum(x*y for x, y in zip(row, weights[k])) % p for k in ks}
             for row in M]

        dist = dict(nx.all_pairs_shortest_path_length(B))
        pairs = {}
        for u, v in combinations(range(b), 2):
            if B.degree[u] == B.degree[v] and dist[u][v] >= 3 and codes[u] != codes[v]:
                raw += 1
                pairs.setdefault(tuple(sorted((codes[u], codes[v]))), (u, v))
        active += bool(pairs)
        distinct += len(pairs)
        for u, v in pairs.values():
            j = next((j for j in range(1, 31) if M[u][j] != M[v][j]), None)
            first_moment[j] += 1
            for k in ks:
                tests += 1
                d = (F[u][k] - F[v][k]) % p
                product = product * d*d % p
                if d == 0:
                    ties += 1
                    verify_tie(B, u, v, k, F[u][k])
    assert bases == expected and tests == distinct * len(ks)
    print(dict(b=b, k_range=(ks.start, ks.stop-1), bases=bases, eligible_bases=active,
               eligible_vertex_pairs=raw, distinct_site_type_pairs=distinct,
               comparisons=tests, residue_ties=ties, product_squared_differences=product,
               first_unequal_moment=dict(first_moment)), flush=True)
```
