```python
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import networkx as nx

P = 998244353
points = (3, 243)
fork = nx.Graph([(0, 1), (0, 2), (0, 3), (3, 4)])
roots = (0, 1, 3, 4)  # hub, short tip, subdivision vertex, long tip
counts = (0, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551,
          1301, 3159, 7741, 19320, 48629, 123867)

def parents(G, root=0):
    order = [root]
    prev = [None]
    p = [0]
    for i, v in enumerate(order):
        for w in G[v]:
            if w != prev[i]:
                order.append(w)
                prev.append(v)
                p.append(i)
    return bytes(p)

gadgets = [parents(fork, r) for r in roots]

def lift(p, g):
    a = bytearray(p)
    for i in range(len(p)):
        start = len(a)
        a.extend(i if j == 0 else start + j - 1 for j in g[1:])
    assert len(a) == 5 * len(p)
    return bytes(a)

def ising(p, x, y, mod=0):
    a, b = [1] * len(p), [x] * len(p)
    for i in range(len(p)-1, 0, -1):
        j = p[i]
        a[j] *= y*a[i] + b[i]
        b[j] *= a[i] + y*b[i]
        if mod:
            a[j] %= mod
            b[j] %= mod
    v = a[0] + b[0]
    return v % mod if mod else v

def adjacent_layer(p):
    n = len(p)
    incident = [[] for _ in p]
    sub = [1 << i for i in range(n)]
    odd = 0
    for i in range(1, n):
        j = p[i]
        incident[j].append(i)
        incident[i].append(i)
        odd |= (1 - ((odd >> j) & 1)) << i
    for i in range(n-1, 0, -1):
        sub[p[i]] |= sub[i]
    hist = [0] * (n+1)
    for edges in incident:
        for i, j in combinations(edges, 2):
            k = (odd ^ sub[i] ^ sub[j]).bit_count()
            hist[k] += 1
            hist[n-k] += 1
    return tuple(hist)

def rooted_shape(p):
    a = [[] for _ in p]
    for i in range(len(p)-1, 0, -1):
        a[p[i]].append(tuple(sorted(a[i])))
    return tuple(sorted(a[0]))

inv = {q: [0] + [pow((1-pow(q, j, P)) % P, -1, P)
                  for j in range(1, 91)] for q in points}

@lru_cache(maxsize=16384)
def stable_message(shape, q):
    # B(q^c) conditions on root color c. Sum each z^j by 1/(1-q^j).
    b = [0, 1]
    for child in shape:
        s, c = stable_message(child, q)
        out = [v*s for v in b] + [0]*(len(c)-1)
        for i in range(1, len(b)):
            for j in range(1, len(c)):
                out[i+j] -= b[i]*c[j]
        b = [v % P for v in out]
    return sum(v*w for v, w in zip(b, inv[q])) % P, tuple(b)

def profile(p):
    t = rooted_shape(p)
    return adjacent_layer(p), tuple(stable_message(t, q)[0] for q in points)

def first_diff(a, b):
    return next(((i, u, v) for i, (u, v) in enumerate(zip(a, b))
                 if u != v), None)

delta = [[1, 1] for _ in roots]
stable_ties = [[0, 0, 0] for _ in roots]
examples = {}
survivors = []
print("n trees two-mod-pairs exact-I-pairs seed-adj-ties lift-adj-ties[0,1,3,4]",
      flush=True)
for n in range(1, 19):
    seen, groups = {}, {}
    total = 0
    trees = (nx.empty_graph(1),) if n == 1 else nx.nonisomorphic_trees(n)
    for G in trees:
        total += 1
        p = parents(G)
        key = (ising(p, 37, 101, P), ising(p, 401, 769, P))
        if key in seen:
            groups.setdefault(key, [seen[key]]).append(p)
        else:
            seen[key] = p
    assert total == counts[n]
    candidates = sum(len(g)*(len(g)-1)//2 for g in groups.values())
    seeds = seed_adj = 0
    adj = [0]*4
    for group in groups.values():
        exact = defaultdict(list)
        # Digit n*i+j stores [x^i y^j]I; every coefficient is < base.
        base = 1 << (n+1)
        for p in group:
            exact[ising(p, base**n, base)].append(p)
        for g in exact.values():
            if len(g) < 2:
                continue
            data = {p: [profile(lift(p, f)) for f in gadgets] for p in g}
            for a, b in combinations(g, 2):
                seeds += 1
                sd = first_diff(adjacent_layer(a), adjacent_layer(b))
                seed_adj += sd is None
                rows = []
                for r, ((ha, va), (hb, vb)) in enumerate(zip(data[a], data[b])):
                    d = first_diff(ha, hb)
                    adj[r] += d is None
                    for j in range(2):
                        diff = (va[j]-vb[j]) % P
                        delta[r][j] = delta[r][j]*diff**2 % P
                        stable_ties[r][j] += diff == 0
                    stable_ties[r][2] += va == vb
                    if va == vb:
                        survivors.append((tuple(a), tuple(b), roots[r]))
                    rows.append((roots[r], d, va, vb))
                pattern = (sd is None, tuple(row[1] is None for row in rows))
                examples.setdefault(pattern, (tuple(a), tuple(b), sd, rows))
    print(n, total, candidates, seeds, seed_adj, adj, flush=True)

print("per-root stable ties [at 3, at 243, at both]:", stable_ties)
print("per-root squared-difference products [at 3, at 243]:", delta)
print("survivors:", len(survivors), survivors[:10])
for pattern, example in sorted(examples.items()):
    print("example", pattern, "parents A/B, first seed layer difference,"
          " rows (root, first lifted layer difference, S_A(3,243), S_B(3,243)):",
          example)
```
