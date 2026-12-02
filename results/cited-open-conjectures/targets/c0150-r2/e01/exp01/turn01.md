```python
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from math import prod
import networkx as nx

p = 998244353
points = (3, 9)
# Entry j is L(z^(j+1)). Modular inversion also checks for poles.
moments = tuple(tuple(pow(1 - pow(q, k, p), -1, p) for k in range(1, 20))
                for q in points)

def rooted(g, v, parent=None):
    if parent is not None and len(g[v]) == 1:
        return ()
    return tuple(sorted(rooted(g, u, v) for u in g[v] if u != parent))

def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % p for x in c)

def total(f, m):
    # f represents F(z)/z, so its constant coefficient multiplies L(z).
    return sum(a*b for a, b in zip(f, m)) % p

def forest(children):
    if not children:
        return ((1,), (1,))
    right = branch(children[-1])
    if len(children) == 1:
        return right
    left = prefix(children[:-1])
    return tuple(multiply(a, b) for a, b in zip(left, right))

prefix = lru_cache(maxsize=8192)(forest)

@lru_cache(maxsize=8192)
def branch(children):
    # The factor supplied to the parent is L(F)-F(z).
    return tuple((total(f, m),) + tuple(-a % p for a in f)
                 for f, m in zip(forest(children), moments))

def residues(g):
    return tuple(total(f, m) for f, m in zip(forest(rooted(g, 0)), moments))

def numerator(g):
    # Independent integer computation by edge inclusion-exclusion.
    n = len(g)
    bound = n*(n-1)//2
    bfs = list(nx.bfs_edges(g, 0))
    index = {v: i for i, v in enumerate([0] + [v for _, v in bfs])}
    edges = [(index[u], index[v], 1 << j) for j, (u, v) in enumerate(bfs)]
    profiles = Counter()
    for mask in range(1 << (n-1)):
        sizes = [1]*n
        parts = []
        for u, v, bit in reversed(edges):
            if mask & bit:
                sizes[u] += sizes[v]
            else:
                parts.append(sizes[v])
        parts.append(sizes[0])
        profiles[tuple(sorted(parts))] += 1

    D = [1] + [0]*bound
    for k in range(1, n+1):
        for i in range(bound, k-1, -1):
            D[i] -= D[i-k]
    P = [0]*(bound+1)
    for parts, count in profiles.items():
        term = D.copy()
        for k in parts:
            for i in range(k, bound+1):
                term[i] += term[i-k]
        sign_count = (-1)**(n-len(parts)) * count
        for i, x in enumerate(term):
            P[i] += sign_count*x
    return tuple(P)

def check_numerator(g, P, key):
    values = []
    for q in points:
        y = 0
        for a in reversed(P):
            y = (y*q + a) % p
        d = prod(1-pow(q, k, p) for k in range(1, len(g)+1)) % p
        values.append(y * pow(d, -1, p) % p)
    assert (values[0] << 32 | values[1]) == key

def canonical_code(g):
    def parentheses(t):
        return "(" + "".join(map(parentheses, t)) + ")"
    return min(parentheses(rooted(g, v)) for v in g)

def scan(n, expected):
    first = {}
    ties = defaultdict(list)
    for i, g in enumerate(nx.nonisomorphic_trees(n)):
        a, b = residues(g)
        key = (a << 32) | b
        if i == 0:
            check_numerator(g, numerator(g), key)
        if key in first:
            if key not in ties:
                ties[key].append(first[key])
            ties[key].append(i)
        else:
            first[key] = i
    assert i+1 == expected
    digest = sha256()
    for key in sorted(first):
        digest.update(key.to_bytes(8, "big"))
    print("order", n, "trees", i+1,
          "distinct_at_3", len({k >> 32 for k in first}),
          "distinct_pairs", len(first),
          "tied_pairs", sum(len(t)*(len(t)-1)//2 for t in ties.values()),
          "sha256_sorted_distinct_pairs_be32", digest.hexdigest(), flush=True)

    if ties:
        wanted = {i: k for k, ids in ties.items() for i in ids}
        groups = defaultdict(list)
        for i, g in enumerate(nx.nonisomorphic_trees(n)):
            if i in wanted:
                P = numerator(g)
                check_numerator(g, P, wanted[i])
                groups[wanted[i], P].append(canonical_code(g))
        exact = 0
        for (_, P), codes in groups.items():
            assert len(set(codes)) == len(codes)
            if len(codes) > 1:
                exact += len(codes)*(len(codes)-1)//2
                print("COUNTEREXAMPLE", n, "canonical_parentheses", codes,
                      "numerator_low_to_high", P, flush=True)
        print("order", n, "exact_equal_pairs", exact, flush=True)

scan(18, 123867)
scan(19, 317955)
```
