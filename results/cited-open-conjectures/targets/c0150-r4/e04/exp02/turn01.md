```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import networkx as nx

p = 65537

def canonical(g):
    degree = list(map(len, g))
    leaves = [u for u, d in enumerate(degree) if d == 1]
    left = len(g)
    while left > 2:
        left -= len(leaves)
        new = []
        for u in leaves:
            for v in g[u]:
                degree[v] -= 1
                if degree[v] == 1:
                    new.append(v)
        leaves = new

    def rooted(u, parent):
        return tuple(sorted(rooted(v, u) for v in g[u] if v != parent))
    return min(rooted(u, -1) for u in leaves)

def evaluator(q, even_only=False):
    weights = [0]
    for k in range(1, 37):
        inv = pow((1 - pow(q, k, p)) % p, -1, p)
        weights.append(0 if even_only and k % 2 else inv)

    @cache
    def rec(tree):
        # f[i] is the coefficient of z^(i+1) for the open root component.
        f = [1]
        for branch in tree:
            closed, g = rec(branch)
            h = [0] * (len(f) + len(g))
            for i, a in enumerate(f):
                h[i] += a * closed
                for j, b in enumerate(g, 1):
                    h[i+j] -= a * b
            f = [a % p for a in h]
        return sum(a * weights[k] for k, a in enumerate(f, 1)) % p, tuple(f)
    return rec

def split(m, edges, single):
    g = [[u ^ 1] for u in range(2*m)]
    d = len(single)
    for u, v in edges:
        a = 2*u + int(u < d and single[u] == v)
        b = 2*v + int(v < d and single[v] == u)
        g[a].append(b)
        g[b].append(a)
    return g

def ties(keys):
    return sum(comb(c, 2) for c in Counter(keys).values())

for L in (8, 9, 10):
    d = L - 2
    totals = Counter()
    gap_product = 1
    sample = None
    class_sizes = []
    # Removing all leaves of S gives exactly a subcubic tree on d vertices.
    for core in nx.nonisomorphic_trees(d):
        if max(dict(core.degree()).values()) > 3:
            continue
        S = [sorted(core[u]) for u in range(d)]
        for u in range(d):
            while len(S[u]) < 3:
                S[u].append(len(S))
                S.append([u])
        m = len(S)
        edges = [(u, v) for u in range(m) for v in S[u] if u < v]
        core_edges = [(u, v) for u, v in edges if v < d]
        codes = {}
        raw = 0
        for single in product(*S[:d]):
            raw += 1
            code = canonical(split(m, edges, single))
            codes.setdefault(code, single)
        assert raw == 3**d and 2*m == 4*L-4

        f3, f9, f81 = (evaluator(q) for q in (3, 9, 81))
        e3, e9 = (evaluator(q, True) for q in (3, 9))
        sc = canonical(S)
        expected_even = tuple(((-1)**m * f(sc)[0]) % p for f in (f9, f81))
        rows = []
        for code, single in codes.items():
            assert (e3(code)[0], e9(code)[0]) == expected_even
            rows.append((f3(code)[0], f9(code)[0], single))
        rows.sort()
        for (a, b, x), (c, e, y) in zip(rows, rows[1:]):
            gap_product = gap_product * ((c-a) if c != a else (e-b)) % p
            if a == c and sample is None:
                sample = (core_edges, x, y, (a, b), (c, e))
            if (a, b) == (c, e):
                print("TWO-POINT CANDIDATE", L, core_edges, x, y, (a, b), flush=True)

        totals.update(hosts=1, assignments=raw, codes=len(rows),
                      pairs=comb(len(rows), 2),
                      ties3=ties(a for a, b, x in rows),
                      ties9=ties(b for a, b, x in rows),
                      ties_both=ties((a, b) for a, b, x in rows))
        class_sizes.append(len(rows))
        for f in (f3, f9, f81, e3, e9):
            f.cache_clear()
    print("leaves", L, dict(totals), "codes_per_host_sorted", sorted(class_sizes),
          "lex_gap_product", gap_product, "first_q3_tie", sample, flush=True)
```
