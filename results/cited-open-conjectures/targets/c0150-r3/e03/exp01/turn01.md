```python
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import comb
import networkx as nx

P = 998244353

def rooted_types(k):
    def code(T, v, parent):
        return tuple(sorted(code(T, w, v) for w in T[v] if w != parent))
    return sorted({code(T, v, None)
                   for T in nx.nonisomorphic_trees(k) for v in T})

def evaluations(trees, k, q):
    n = 4*k + 2
    w = [None] + [pow(1 - pow(q, j, P), -1, P) for j in range(1, n+1)]

    @cache
    def G(tree):
        # If h is the product of child G's, F(z) = z*h(z).
        h = [1]
        for child in tree:
            g = G(child)
            r = [0] * (len(h) + len(g) - 1)
            for i, x in enumerate(h):
                for j, y in enumerate(g):
                    r[i+j] += x*y
            h = [v % P for v in r]
        s = sum(x*w[i+1] for i, x in enumerate(h)) % P
        return (s,) + tuple(-x % P for x in h)

    gs = [G(t) for t in trees]
    assert all(len(g) == k+1 for g in gs)
    moments = [[sum(x*w[i+j+1] for j, x in enumerate(g)) % P
                for i in range(k+1)] for g in gs]
    M = [[sum(x*y for x, y in zip(g, m)) % P for m in moments] for g in gs]
    assert all(M[i][j] == M[j][i] for i in range(len(M)) for j in range(i))

    def whole(a, b, c, d):
        right = tuple(sorted((trees[c], trees[d])))
        return G(tuple(sorted((trees[a], trees[b], right))))[0]

    return M, whole

def minor(M, a, b, c, d):
    return (M[a][b]*M[d][c] - M[a][c]*M[d][b]) % P

def screen(M):
    N = len(M)
    inv = [[pow(x, -1, P) if x else 0 for x in row] for row in M]
    hits = []
    covered = 0
    for b, c in combinations(range(N), 2):
        if b == 0:
            continue
        buckets = defaultdict(list)
        zeros = []
        for d in range(N):
            if d == b or d == c:
                continue
            # Retain earlier rows a < b: the least of the four indices is
            # then a, so a minor and its transpose are not counted twice.
            covered += min(b, d)
            x, y = M[b][d], M[c][d]
            if x == y == 0:
                hits.extend((a, b, c, d) for a in range(min(b, d)))
                if d < b:
                    zeros.append(d)
            else:
                key = x * inv[c][d] % P if y else P
                hits.extend((a, b, c, d) for a in buckets.get(key, ()))
                hits.extend((a, b, c, d) for a in zeros)
                if d < b:
                    buckets[key].append(d)
    assert covered == 3*comb(N, 4)
    assert all(minor(M, *h) == 0 for h in hits)
    return covered, hits

for k, expected in [(8, 115), (9, 286)]:
    trees = rooted_types(k)
    N = len(trees)
    assert N == expected
    M3, whole3 = evaluations(trees, k, 3)
    M9, whole9 = evaluations(trees, k, 9)
    covered, ties = screen(M3)
    for a, b, c, d in [(0, 1, 2, N-1), *ties]:
        for M, whole in [(M3, whole3), (M9, whole9)]:
            assert minor(M, a, b, c, d) == (
                whole(a, b, c, d) - whole(a, c, b, d)
            ) % P
    survivors = [h for h in ties if minor(M9, *h) == 0]
    print(f"k={k} vertices={4*k+2} rooted_types={N} four_sets={comb(N,4)} "
          f"distinct_comparisons={covered} q3_ties={len(ties)} "
          f"q3_and_q9_ties={len(survivors)}", flush=True)
    for h in ties[:10]:
        print("  indices (a,b,c,d):", h, "q=9 difference:", minor(M9, *h))
    for h in survivors:
        print("  SURVIVOR branches (a,b,c,d) as nested child tuples:",
              tuple(trees[i] for i in h))
```
