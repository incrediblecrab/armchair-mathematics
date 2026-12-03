```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb
import networkx as nx

# Independently verify the two edge benchmarks from the missing-edge
# definition, and test the join oracle on explicit hosts attaining them.
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def adjacency(n, edges):
    A = [0] * n
    for u, v in edges:
        A[u] |= 1 << v
        A[v] |= 1 << u
    return A

def rooted(A, u, left, cap):
    best = 1
    if cap > 1:
        for v in bits(A[u] & left):
            best = max(best, 1 + rooted(A, v, left ^ (1 << v), cap - 1))
            if best == cap:
                break
    return best

def component_types(k, m, budget):
    # Every connected component is a spanning tree plus extra edges.
    # Retain exactly internally P_k-saturated components. For deciding
    # whether EVERY edge to another component makes P_k, only the minimum
    # over roots of the longest path starting there is needed.
    out = set()
    for c in range(1, m + 1):
        if c < k:
            if comb(c, 2) <= budget:
                out.add((c, comb(c, 2), c))
            continue
        if c - 1 > budget:
            continue
        full = (1 << c) - 1
        pairs = list(combinations(range(c), 2))
        for tree in nx.nonisomorphic_trees(c):
            base = list(tree.edges())
            optional = [(u, v) for u, v in pairs if not tree.has_edge(u, v)]
            for j in range(min(len(optional), budget - c + 1) + 1):
                for extra in combinations(optional, j):
                    A = adjacency(c, base + list(extra))
                    lengths = [rooted(A, u, full ^ (1 << u), k) for u in range(c)]
                    if max(lengths) == k:
                        continue
                    for u, v in optional:
                        if A[u] >> v & 1:
                            continue
                        A[u] |= 1 << v
                        A[v] |= 1 << u
                        makes_path = any(rooted(A, w, full ^ (1 << w), k) == k
                                         for w in range(c))
                        A[u] ^= 1 << v
                        A[v] ^= 1 << u
                        if not makes_path:
                            break
                    else:
                        out.add((c, c - 1 + j, min(lengths)))
    return sorted(out)

def edge_spectrum(k, m, budget):
    types = component_types(k, m, budget)
    found = set()
    def assemble(i, order, size, minroot):
        if order == m:
            found.add(size)
            return
        for j in range(i, len(types)):
            c, h, r = types[j]
            if order + c <= m and size + h <= budget and minroot + r >= k:
                assemble(j, order + c, size + h, min(minroot, r))
    assemble(0, 0, 0, k)
    return sorted(found)

def exact_L(A, k):
    n = len(A)
    full = (1 << n) - 1
    @lru_cache(None)
    def clique(X):
        if X == 0:
            return 0
        b = X & -X
        return max(clique(X ^ b), 1 + clique((X ^ b) & A[b.bit_length() - 1]))
    best = -1
    for P in combinations(range(n), k):
        common, mask = full, 0
        for u in P:
            common &= A[u]
            mask |= 1 << u
        r = clique(common)
        if r > best and any(rooted(A, u, mask ^ (1 << u), k) == k for u in P):
            best = r
    return best

for k, m, budget, D in [
    (4, 5, 4, [(0, 1), (2, 3), (2, 4), (3, 4)]),
    (6, 10, 9, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5),
                (2, 6), (2, 7), (3, 8), (3, 9)])
]:
    spectrum = edge_spectrum(k, m, budget)
    print("k,m =", k, m, "attainable P_k-saturated sizes <=", budget, ":", spectrum,
          flush=True)
    assert spectrum == [budget]
    for s in (4, 5):
        n = s + m
        E = D + [(u, v) for u, v in combinations(range(n), 2) if v >= m]
        A = adjacency(n, E)
        before = exact_L(A, k)
        post = Counter()
        for u, v in combinations(range(n), 2):
            if not (A[u] >> v & 1):
                A[u] |= 1 << v
                A[v] |= 1 << u
                post[exact_L(A, k)] += 1
                A[u] ^= 1 << v
                A[v] ^= 1 << u
        assert before < s <= min(post) and len(E) == comb(s, 2) + s*m + budget
        print("sharp host k,s,n =", k, s, n, "edges =", len(E), "L =", before,
              "L after adding each missing edge:", dict(sorted(post.items())), flush=True)
```
