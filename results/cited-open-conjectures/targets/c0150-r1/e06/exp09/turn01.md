```python
from collections import Counter
from math import comb
import networkx as nx

P = 998244353
profiles = [(2, 2, 0, 1, 1), (2, 0, 1, 2, 1)]

def core(profile):
    H = nx.path_graph(5)
    for v, count in enumerate(profile):
        for _ in range(count):
            H.add_edge(v, len(H))
    return H

def two_color_table(H):
    table = Counter()
    for mask in range(1 << len(H)):
        A = {v for v in H if mask >> v & 1}
        aa = sum(u in A and v in A for u, v in H.edges)
        bb = sum(u not in A and v not in A for u, v in H.edges)
        paths_a = sum(4 - H.degree(v) for v in A)
        table[len(A), aa, bb, paths_a] += 1
    return table

def decorate(H, ell):
    T = nx.empty_graph(len(H))
    for u, v in H.edges:
        w = len(T)
        T.add_edges_from([(u, w), (w, v)])
    for v in H:
        for _ in range(4 - H.degree(v)):
            u = v
            for _ in range(ell):
                w = len(T)
                T.add_edge(u, w)
                u = w
    assert nx.is_tree(T) and len(T) == 21 + 24 * ell
    assert {v for v in T if T.degree(v) == 4} == set(H)
    for u in H:
        recovered = {w for v in T[u] for w in T[v] if w != u and T.degree(w) == 4}
        assert recovered == set(H[u])
    return T

def stable_value(T, q):
    inv = [0] + [pow(1 - pow(q, j, P), -1, P) for j in range(1, len(T) + 1)]
    def visit(v, parent):
        b = [0, 1]
        for u in T[v]:
            if u == parent:
                continue
            g, s = visit(u, v)
            factor = [s] + [-x for x in g[1:]]
            out = [0] * (len(b) + len(g) - 1)
            for i, x in enumerate(b):
                for j, y in enumerate(factor):
                    out[i + j] += x * y
            b = [x % P for x in out]
        return b, sum(x * inv[j] for j, x in enumerate(b)) % P
    return visit(2, None)[1]

def initial_coefficients(T, K):
    # A base digit holds a coefficient without carries: even unrestricted
    # assignments of total weight <= K number at most binom(n+K,n).
    width = comb(len(T) + K, K).bit_length()
    digit = (1 << width) - 1
    mask = (1 << (width * (K + 1))) - 1
    def visit(v, parent):
        f = [1 << (width * c) for c in range(K + 1)]
        for u in T[v]:
            if u == parent:
                continue
            child = visit(u, v)
            total = sum(child)
            f = [(x * (total - y)) & mask for x, y in zip(f, child)]
        return f
    packed = sum(visit(2, None))
    return [(packed >> (width * j)) & digit for j in range(K + 1)]

H, J = map(core, profiles)
assert not nx.is_isomorphic(H, J)
a, b = map(two_color_table, (H, J))
assert a == b and sum(a.values()) == 2048
print("Two-core-color table: equal;", len(a), "bins;", sum(a.values()), "assignments")

for ell in (1, 2, 3):
    T, U = (decorate(h, ell) for h in (H, J))
    values = {q: (stable_value(T, q), stable_value(U, q)) for q in (3, 243)}
    K = len(T)
    x, y = (initial_coefficients(t, K) for t in (T, U))
    first = next(((j, x[j], y[j]) for j in range(K + 1) if x[j] != y[j]), None)
    print("ell =", ell, "order =", len(T), "full residues (A,B) =", values,
          "first unequal coefficient (weight,A,B) through", K, "=", first)
```
