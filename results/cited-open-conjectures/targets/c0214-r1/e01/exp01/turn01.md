```python
from collections import Counter
from fractions import Fraction
from math import comb, lcm, prod

def addition_edges(ideals, cells):
    index = {d: i for i, d in enumerate(ideals)}
    return [[(index[d ^ x], j) for j, d in enumerate(ideals)
             if d & x and (d ^ x) in index] for x in cells]

def strict_powers(a, edges, depth, states):
    v = [0] * states
    v[a] = 1
    yield v
    for _ in range(depth):
        w = v.copy()
        # Each containment has exactly one path adding its missing cells
        # in the fixed topological order. Thus this sweep applies Z.
        for pairs in edges:
            for i, j in pairs:
                w[j] += w[i]
        v = [x - y for x, y in zip(w, v)]
        yield v

star = [0] + [1 | (s << 1) for s in range(16)]
edges = addition_edges(star, [1 << i for i in range(5)])
v = list(strict_powers(0, edges, 5, len(star)))
assert sum(Fraction((-1)**(k-1) * v[k][-1], k)
           for k in range(1, 6)) == Fraction(-1, 30)

N = 9
W = N + 1
P = [tuple(j for j in range(N, 0, -1) if s & (1 << (j-1)))
     for s in range(1 << N)]
D = [sum(1 << (W*i+j) for i, r in enumerate(p) for j in range(i, i+r))
     for p in P]
cells = [1 << (W*i+j) for i in range(N) for j in range(i, N)]
edges = addition_edges(D, cells)
H = len(cells)
den = lcm(*range(1, H+1))
weight = [0] + [(-1)**(k-1) * (den // k) for k in range(1, H+1)]
corners = [sum(x-y >= 2 for x, y in zip(p, p[1:])) >= 2 for p in P]

def connected(d):
    u = d & -d
    while True:
        w = u | (d & ((u << 1) | (u >> 1) | (u << W) | (u >> W)))
        if w == u:
            return u == d
        u = w

def staircase(r, t):
    return prod(Fraction(t+i+j-2, i+j-1)
                for j in range(1, r+1) for i in range(1, j+1))

stats = {g: Counter() for g in ("all nonempty", "connected", "priority")}
least = {}
negative = None
for a in sorted(range(len(P)), key=lambda a: (not corners[a], sum(P[a]))):
    depth = H - sum(P[a])
    rows = list(strict_powers(a, edges, depth, len(P)))
    if depth:
        assert rows[1] == [int(a != b and (D[a] & D[b]) == D[a])
                           for b in range(len(P))]
    if a == 0:
        for r in range(1, N+1):
            b = (1 << r) - 1
            m = sum(P[b])
            for t in range(m+1):
                assert sum(comb(t, k)*rows[k][b] for k in range(t+1)) == staircase(r, t)

    for b in range(len(P)):
        if a == b or D[a] & ~D[b]:
            continue
        d = D[b] ^ D[a]
        m = d.bit_count()
        value = sum(weight[k] * rows[k][b] for k in range(1, m+1))
        sign = (value > 0) - (value < 0)
        conn = connected(d)
        focus = conn and corners[a] and corners[b] and len(P[b])-len(P[a]) >= 2
        groups = ["all nonempty"] + (["connected"] if conn else []) + (["priority"] if focus else [])
        for g in groups:
            stats[g][sign] += 1
            key = (value, m, P[b], P[a])
            if sign > 0 and (g not in least or key < least[g]):
                least[g] = key
        if sign < 0:
            key = (not focus, m, P[b], P[a])
            if negative is None or key < negative[0]:
                negative = (key, Fraction(value, den), [rows[k][b] for k in range(1, m+1)])

total = sum(stats["all nonempty"].values()) + len(P)
assert total == staircase(N, 3)
print("partitions:", len(P), "intervals including equality:", total, "empty shapes:", len(P))
for g, counts in stats.items():
    print(g, "negative/zero/positive:", [counts[s] for s in (-1, 0, 1)])
    if g in least:
        x, m, lam, mu = least[g]
        print("  smallest positive:", Fraction(x, den), "cells:", m, "lambda:", lam, "mu:", mu)
if negative:
    (_, m, lam, mu), x, c = negative
    assert sum(Fraction((-1)**(k-1)*v, k) for k, v in enumerate(c, 1)) == x
    print("NEGATIVE CERTIFICATE: lambda =", lam, "mu =", mu, "c_1,...,c_m =", c, "[t] =", x)
```
