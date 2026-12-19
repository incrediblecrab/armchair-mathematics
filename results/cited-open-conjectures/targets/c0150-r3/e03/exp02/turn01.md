```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx

P = 998244353
points = (3, 9)
L = {q: [0] + [pow(1 - pow(q, k, P), -1, P) for k in range(1, 77)]
     for q in points}

def parents(g):
    labels = {0: 0}
    par = [-1]
    for u, v in nx.bfs_edges(g, 0):
        labels[v] = len(par)
        par.append(labels[u])
    return tuple(par)

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i + j] += x * y
    return c

def laplacian_h(par):
    n = len(par)
    degree = [0] + [1] * (n - 1)
    for u in par[1:]:
        degree[u] += 1
    # d and minor are determinants of yI-L on the assembled vertices,
    # before and after deleting the root. Diagonals use the original degrees.
    d = [[-k, 1] for k in degree]
    minor = [[1] for _ in par]
    for v in range(n - 1, 0, -1):
        u = par[v]
        new = mul(d[u], d[v])
        for i, c in enumerate(mul(minor[u], minor[v])):
            new[i] -= c
        minor[u] = mul(minor[u], d[v])
        d[u] = new
    assert (d[0][0], d[0][1], d[0][-2], d[0][-1]) == (
        0, (-1)**(n - 1) * n, -2 * (n - 1), 1)
    return tuple(d[0][1:])  # ascending coefficients of det(yI-L)/y

def expand(par, t):
    out = [-1]
    core = [0]
    for u in par[1:]:
        s = len(out)
        out.append(core[u])
        core.append(len(out))
        out.append(s)
        out.extend([s] * t)
    assert len(out) == len(par) + (1 + t) * (len(par) - 1)
    return out

def specialization(par, q):
    ell = L[q]
    def total(f):
        return sum(x * y for x, y in zip(f, ell)) % P
    f = [[0, 1] for _ in par]
    for v in range(len(par) - 1, 0, -1):
        u = par[v]
        factor = [total(f[v])] + [-x for x in f[v][1:]]
        f[u] = [x % P for x in mul(f[u], factor)]
    return total(f[0])

path3 = (-1, 0, 1)
assert laplacian_h(path3) == (3, -4, 1)
for q in points:
    p1, p2, p3 = L[q][1:4]
    assert specialization(path3, q) == (p1**3 - 2*p1*p2 + p3) % P

totals = [[0] * 4 for _ in range(4)]
products = [[1, 1] for _ in range(4)]
sample = None
survivors = []
for m, expected in zip(range(11, 17), (235, 551, 1301, 3159, 7741, 19320)):
    buckets = defaultdict(list)
    for g in nx.nonisomorphic_trees(m):
        par = parents(g)
        buckets[laplacian_h(par)].append(par)
    assert sum(map(len, buckets.values())) == expected
    repeated = {h: group for h, group in buckets.items() if len(group) > 1}
    counts = [[0] * 4 for _ in range(4)]
    for h, group in repeated.items():
        for t in range(4):
            vals = []
            for par in group:
                tree = expand(par, t)
                vals.append(tuple(specialization(tree, q) for q in points))
            for i, j in combinations(range(len(group)), 2):
                x, y = vals[i], vals[j]
                row = counts[t]
                row[0] += 1
                row[1] += x[0] == y[0]
                row[2] += x[1] == y[1]
                row[3] += x == y
                for k in range(2):
                    products[t][k] = products[t][k] * (x[k] - y[k])**2 % P
                if x == y:
                    survivors.append((m, t, group[i], group[j], x))
                if sample is None:
                    sample = (m, t, group[i], group[j], h, x, y)
    for t in range(4):
        for k in range(4):
            totals[t][k] += counts[t][k]
    print("m,cores,bucket-size histogram (nonsingletons),"
          " [pairs,tie3,tie9,tieBoth] for t=0..3:",
          m, expected, dict(sorted(Counter(map(len, repeated.values())).items())),
          counts, flush=True)

print("Totals by t [pairs,tie3,tie9,tieBoth]:", totals)
print("Products of squared within-bucket differences mod P by t, at (3,9):", products)
print("Sample (m,t,parentsA,parentsB,h ascending,residuesA,residuesB):", sample)
print("Survivors (m,t,parentsA,parentsB,common residues):", survivors)
```
