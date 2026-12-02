```python
from functools import lru_cache
from math import comb
import networkx as nx

P = 998244353
Q = (3, 9)
D = range(2, 7)
# Largest decorated tree: 16 + 8*6 = 64. Inversion checks every denominator.
p = {q: [None] + [pow(1 - pow(q, j, P), -1, P) for j in range(1, 65)] for q in Q}

def rooted(G, v, parent=None):
    return tuple(sorted(rooted(G, u, v) for u in G[v] if u != parent))

def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % P for x in c)

@lru_cache(None)
def leaf_factor(d, q):
    return tuple((-1)**j * comb(d, j) * pow(p[q][1], d-j, P) % P
                 for j in range(d+1))

@lru_cache(maxsize=4096)
def message(shape, attach, d, q):
    # Return coefficients of S-B(z). At root color i, B(q^i) is its
    # contribution. Each added leaf contributes p_1-z independently.
    a = leaf_factor(d, q) if attach else (1,)
    for child in shape:
        a = multiply(a, message(child, not attach, d, q))
    # B(z)=z*a(z); summing z^j over colors gives 1/(1-q^j).
    s = sum(x*p[q][j+1] for j, x in enumerate(a)) % P
    return (s,) + tuple(-x % P for x in a)

def values(shape, d, q):
    return tuple(message(shape, side, d, q)[0] for side in (True, False))

example = nx.path_graph(range(1, 9))
example.add_edges_from([(2, 9), (2, 10), (3, 11), (3, 12)])
ex = rooted(example, 1)
print("Explicit example: residues (side containing 1, opposite side)")
for d in D:
    print("d =", d, {q: values(ex, d, q) for q in Q})

def decorated(G, side, d):
    T = G.copy()
    for v in side:
        T.add_edges_from((v, (v, i)) for i in range(d))
    return T

def canonical(T):
    def encode(t):
        return "(" + "".join(encode(c) for c in t) + ")"
    return min(encode(rooted(T, v)) for v in T)

for n, expected in [(12, 551), (14, 3159), (16, 19320)]:
    total = balanced = degree_equal = symmetric = eligible = 0
    ties = {d: [0, 0, 0] for d in D}
    for G in nx.nonisomorphic_trees(n):
        total += 1
        v = next(iter(G))
        dist = nx.single_source_shortest_path_length(G, v)
        B = [u for u in G if dist[u] % 2 == 0]
        W = [u for u in G if dist[u] % 2 == 1]
        if len(B) != len(W):
            continue
        balanced += 1
        if sorted(G.degree[u] for u in B) != sorted(G.degree[u] for u in W):
            continue
        degree_equal += 1
        shape = rooted(G, v)
        # A side swap exists iff some vertex of W has the same rooted code as v.
        if any(G.degree[u] == G.degree[v] and rooted(G, u) == shape for u in W):
            symmetric += 1
            continue
        eligible += 1
        for d in D:
            x, y = values(shape, d, 3)
            z, w = values(shape, d, 9)
            ties[d][0] += (x == y)
            ties[d][1] += (z == w)
            if x == y and z == w:
                ties[d][2] += 1
                print("JOINT TIE", n, d, sorted(G.edges()), B, W,
                      canonical(decorated(G, B, d)), canonical(decorated(G, W, d)),
                      flush=True)
    assert total == expected and symmetric + eligible == degree_equal
    print("order, total, balanced, degree-equal, side-symmetric, eligible, pairs:",
          n, total, balanced, degree_equal, symmetric, eligible, eligible*len(D))
    print("ties by d: (at 3, at 9, at both)", ties, flush=True)
```
