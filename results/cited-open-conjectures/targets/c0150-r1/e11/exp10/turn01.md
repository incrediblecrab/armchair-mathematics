```python
from itertools import combinations
from functools import cache
from fractions import Fraction
from math import comb

P, q, n = 998244353, 3, 286
p = [0] + [pow((1 - pow(q, j, P)) % P, -1, P) for j in range(1, n + 1)]

def graph(order, edges):
    g = [[] for _ in range(order)]
    for a, b in edges:
        g[a].append(b)
        g[b].append(a)
    return g

def edges(g):
    return [(a, b) for a, ns in enumerate(g) for b in ns if a < b]

def core(links, arms):
    e, k = [], 3
    for i, length in enumerate(links):
        a = i
        for _ in range(length - 1):
            e.append((a, k))
            a, k = k, k + 1
        e.append((a, i + 1))
    for i, (leaves, twigs) in enumerate(arms):
        for _ in range(leaves):
            e.append((i, k))
            k += 1
        for _ in range(twigs):
            e.extend([(i, k), (k, k + 1)])
            k += 2
    assert (k, len(e)) == (26, 25)
    return graph(k, e)

cores = [core((1, 1), ((1, 3), (3, 3), (3, 2))),
         core((1, 2), ((3, 3), (3, 3), (0, 2)))]
u, v = 9, 10
cell_edges = [(i, i + 1) for i in (0, 1, 3, 4, 6, 7)]
cell_edges += [(1, u), (u, 3), (4, v), (v, 6)]
cell = graph(11, cell_edges)
internal = [(11*i + a, 11*i + b) for i in range(26) for a, b in cell_edges]

def rooted(g, a, parent=-1):
    return tuple(sorted(rooted(g, b, a) for b in g[a] if b != parent))

@cache
def stable(t):
    # B(q^c) conditions on root color c. Sum over c by z^j -> p_j.
    B = [0, 1]
    for child in t:
        C, S = stable(child)
        factor = [S] + [(-x) % P for x in C[1:]]
        out = [0] * (len(B) + len(C) - 1)
        for i, x in enumerate(B):
            if x:
                for j, y in enumerate(factor):
                    out[i+j] += x*y
        B = [x % P for x in out]
    assert len(B) <= len(p)
    return tuple(B), sum(x*y for x, y in zip(B, p)) % P

# A matching-polynomial coefficient is at most 2^285; digits cannot carry.
base = 1 << 288
@cache
def matching(t):
    free = total = 1
    for child in t:
        f, s = matching(child)
        free, total = free*s, total*s + base*free*f
    return free, total

def digits(x):
    out = []
    while x:
        x, d = divmod(x, base)
        out.append(d)
    return out

assert matching(rooted(cell, u)) == matching(rooted(cell, v))
assert matching(rooted(cores[0], 1))[1] == matching(rooted(cores[1], 1))[1]
H, M = matching(rooted(cell, u))
print("cell M, deleted H:", digits(M), digits(H))
print("root degree and neighbor degrees:",
      [(len(cell[r]), sorted(len(cell[b]) for b in cell[r])) for r in (u, v)])
print("core matching numbers:", digits(matching(rooted(cores[0], 1))[1]))

marks = [a for k in range(3) for a in combinations(range(26), k)]
values = []
common_matching = None
for side, g in enumerate(cores):
    rows, profiles = [], set()
    for exc in marks:
        roots = [11*i + (v if i in exc else u) for i in range(26)]
        E = internal + [(roots[a], roots[b]) for a, b in edges(g)]
        G = graph(n, E)
        t = rooted(G, roots[1])
        B, s = stable(t)
        assert len(B) == n + 1
        rows.append(s)

        mt = matching(t)[1]
        if common_matching is None:
            common_matching = mt
        assert mt == common_matching
        m = len(E)
        m2, m3 = ((mt >> (288*k)) % base for k in (2, 3))
        wedge = sum(comb(len(ns), 2) for ns in G)
        star = sum(comb(len(ns), 3) for ns in G)
        path = sum((len(G[a])-1)*(len(G[b])-1) for a, b in E)
        assert m2 + wedge == comb(m, 2)
        mixed = comb(m, 3) - m3 - star - path

        # [h^3] h^n S(1-h), by forests of at most three selected edges.
        cubic = (-Fraction(m, 8) + Fraction(m2, 4) + Fraction(wedge, 3)
                 - Fraction(m3, 8) - Fraction(mixed, 6) - Fraction(star + path, 4))
        profiles.add((wedge, m2, m3, star, path, mixed, cubic))
    values.append(rows)
    print("side", side, "markings", len(rows), "unmarked residue", rows[0],
          "distinct residues by k",
          [len({s for a, s in zip(marks, rows) if len(a) == k}) for k in range(3)])
    print("profiles (wedges,m2,m3,stars,P4,mixed,cubic):", sorted(profiles))

delta, ties = 1, []
for a, x in zip(marks, values[0]):
    for b, y in zip(marks, values[1]):
        d = (x-y) % P
        delta = delta*d*d % P
        if d == 0:
            ties.append((a, b))
print("cross pairs, ties, Delta(3):", len(marks)**2, len(ties), delta)
if ties:
    print("first tied markings:", ties[:10])
```
