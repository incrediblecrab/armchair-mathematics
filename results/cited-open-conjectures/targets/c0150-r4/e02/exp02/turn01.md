```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx

p = 998244353
points = (3, 9)
inv = {q: [0] + [pow(1 - pow(q, k, p), -1, p) for k in range(1, 60)]
       for q in points}

def laplacian_key(adj):
    # All coefficients of det(xI+L) are nonnegative. Their sum is
    # det(I+L) <= prod_v(1+deg(v)) < 3^m, so base 4^m is carry-free.
    m = len(adj)
    bits = 2 * m
    x = 1 << bits
    def visit(v, parent):
        a, b = x + len(adj[v]), 1  # subtree determinant, root-deleted minor
        for u in adj[v]:
            if u != parent:
                c, d = visit(u, v)
                a, b = a*c - b*d, b*c
        return a, b
    z = visit(0, -1)[0]
    coeff = tuple((z >> (bits*i)) & (x-1) for i in range(m+1))
    assert coeff[:2] == (0, m) and coeff[-2:] == (2*m-2, 1)
    return coeff

def lift(edges, m, r):
    adj = [[] for _ in range((r+2)*m-1)]
    def join(u, v):
        adj[u].append(v)
        adj[v].append(u)
    for w, (u, v) in enumerate(edges, m):
        join(u, w)
        join(w, v)
    for u in range(m):
        for j in range(r):
            join(u, 2*m-1 + r*u + j)
    return adj

def matching_key(adj):
    # Evaluate sum_M x^|M| in a base exceeding the number of edge subsets.
    x = 1 << len(adj)
    def visit(v, parent):
        a = b = 1  # unrestricted matchings, matchings not covering v
        for u in adj[v]:
            if u != parent:
                c, d = visit(u, v)
                a, b = a*c + x*b*d, b*c
        return a, b
    return visit(0, -1)[0]

def stable(adj, q):
    def visit(v, parent):
        f = [0, 1]
        for u in adj[v]:
            if u == parent:
                continue
            h, total = visit(u, v)
            g = [total] + [-a for a in h[1:]]
            out = [0] * (len(f) + len(g) - 1)
            for i, a in enumerate(f):
                if a:
                    for j, b in enumerate(g):
                        out[i+j] += a*b
            f = [a % p for a in out]
        total = sum(a*b for a, b in zip(f, inv[q], strict=False)) % p
        return f, total
    return visit(0, -1)[1]

expected = (235, 551, 1301, 3159, 7741)
survivors = []
sample = None
products = [[1, 1] for _ in range(3)]
pair_total = 0

for m, count in zip(range(11, 16), expected):
    buckets = defaultdict(list)
    for T in nx.nonisomorphic_trees(m):
        adj = [tuple(T[v]) for v in range(m)]
        edges = tuple(sorted((min(a,b), max(a,b)) for a,b in T.edges()))
        buckets[laplacian_key(adj)].append(edges)
    assert sum(map(len, buckets.values())) == count
    hist = Counter(len(g) for g in buckets.values() if len(g) > 1)
    pairs = sum(h*s*(s-1)//2 for s, h in hist.items())
    pair_total += pairs
    ties = [[0, 0, 0] for _ in range(3)]
    for coeff, group in buckets.items():
        if len(group) < 2:
            continue
        for r in range(3):
            lifts = [lift(e, m, r) for e in group]
            assert len({matching_key(a) for a in lifts}) == 1
            vals = [tuple(stable(a, q) for q in points) for a in lifts]
            for i, j in combinations(range(len(group)), 2):
                equal = tuple(vals[i][k] == vals[j][k] for k in range(2))
                for k in range(2):
                    ties[r][k] += equal[k]
                    products[r][k] = products[r][k] * (vals[i][k]-vals[j][k])**2 % p
                if all(equal):
                    ties[r][2] += 1
                    survivors.append((m, r, group[i], group[j], vals[i]))
                if sample is None:
                    sample = (m, r, group[i], group[j], coeff, vals[i], vals[j])
    print("m, seeds, nonsingleton bucket size:count, seed pairs, ties (3,9,both) by r:",
          m, count, dict(sorted(hist.items())), pairs, ties, flush=True)

print("seed pairs, lift comparisons:", pair_total, 3*pair_total)
print("products of squared residue differences: rows r=0,1,2; columns q=3,9:", products)
print("first example (m,r,E1,E2,det(xI+L) low-to-high,residues1,residues2):", sample)
print("survivors:", survivors)
```
