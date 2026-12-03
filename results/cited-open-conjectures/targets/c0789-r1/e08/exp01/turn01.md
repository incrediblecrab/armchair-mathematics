```python
from itertools import combinations
from functools import reduce
from operator import or_
from collections import Counter

# 0=u, 1=v, 2+x=A_x, 9+x=B_x. Bit i is edge i in lexicographic order.
V = range(16)
edges = list(combinations(V, 2))
idx = {e: i for i, e in enumerate(edges)}
def edge(x, y):
    return 1 << idx[tuple(sorted((x, y)))]
def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b
def perm(a, t):
    return [x if x < 2 else 2 + 7*((x-2)//7) + (a*((x-2)%7)+t)%7 for x in V]
def edgeperm(p):
    return {1 << i: edge(p[x], p[y]) for i, (x, y) in enumerate(edges)}
def image(m, p):
    return sum(p[b] for b in bits(m))

D = edgeperm(perm(2, 0))
T = [edgeperm(perm(1, t)) for t in range(7)]
fixed = {0, 1, 2, 9}
moving = sorted(set(V) - fixed)
stars = [sum(edge(x, y) for y in V if y != x) for x in V]

orbs = set()
for x, y in combinations(moving, 2):
    b = edge(x, y)
    o = b | D[b] | D[D[b]]
    assert o.bit_count() == 3
    orbs.add(o)
assert len(orbs) == 22
tails = []
for choice in combinations(sorted(orbs), 4):
    m = reduce(or_, choice)
    if all((m & stars[x]).bit_count() == 2 for x in moving):
        tails.append(m)
tails.sort()
assert len(set(tails)) == len(tails) == 397

# Normalize pencil signs: 0 on the distinguished column; on edge xy
# (x<y), sign bits 0 at pencil x and 1 at pencil y. The pencil/pencil
# equations allow precisely this normalization by row and column flips.
# Pencil/factor equations then orient each factor with one edge in and
# one out at each vertex. Reversing any one cycle is an independent bit.
def flags(m, slot):
    adj = [[] for _ in V]
    for b in bits(m):
        x, y = edges[b.bit_length()-1]
        adj[x].append(y)
        adj[y].append(x)
    assert all(len(z) == 2 for z in adj)
    seen, ans, ncy = set(), {}, 0
    for start in V:
        if start in seen:
            continue
        variable = 1 << (1 + 5*slot + ncy)
        ncy += 1
        prev, x = -1, start
        while x not in seen:
            seen.add(x)
            h, k = adj[x]
            y = h if h != prev else k
            ans[edge(x, y)] = variable | int(x > y)
            prev, x = x, y
        assert x == start
    assert ncy <= 5 and len(ans) == 16
    return ans

# Bit zero is the constant; a row reducing to 1 certifies inconsistency.
def basis(rows):
    piv = {}
    for z in rows:
        while z > 1:
            k = z.bit_length()
            if k not in piv:
                piv[k] = z
                break
            z ^= piv[k]
        if z == 1:
            return None
    return tuple(piv.values())

def rectangle(r, s):
    m, f = r
    n, g = s
    h = m & n
    a = h & -h
    b = h ^ a
    assert b and not b & (b-1)
    return 1 ^ f[a] ^ g[a] ^ f[b] ^ g[b]

seeds = []
for q, (i, j) in enumerate([(1, 2), (1, 9), (2, 9)]):
    k, = fixed - {0, i, j}
    core = edge(0, i) | edge(0, j) | edge(k, i) | edge(k, j)
    keep = {}
    hist = Counter()
    for h, tail in enumerate(tails):
        m = core | tail
        assert image(m, D) == m
        orbit = [image(m, p) for p in T]
        assert len(set(orbit)) == 7
        profile = tuple(sorted((m & n).bit_count() for n in orbit[1:]))
        hist[profile] += 1
        if profile != (2,)*6:
            continue
        rows = [(n, flags(n, 7*q+t)) for t, n in enumerate(orbit)]
        eq = basis(rectangle(r, s) for r, s in combinations(rows, 2))
        keep[h] = (rows, eq)
    seeds.append(keep)
    print("short", (i, j), "enumerated", sum(hist.values()),
          "internally unsigned", len(keep),
          "internally signable", sum(eq is not None for _, eq in keep.values()),
          flush=True)

U, S = {}, {}
for q, p in combinations(range(3), 2):
    ug, sg = {}, {}
    for h, (rows, eq) in seeds[q].items():
        ug[h], sg[h] = set(), {}
        for k, (other, feq) in seeds[p].items():
            if not all((rows[0][0] & n).bit_count() == 2 for n, _ in other):
                continue
            ug[h].add(k)
            if eq is not None and feq is not None:
                z = basis((*eq, *feq, *(rectangle(r, s) for r in rows for s in other)))
                if z is not None:
                    sg[h][k] = z
    U[q, p], S[q, p] = ug, sg
    print("pair", (q, p), "unsigned", sum(map(len, ug.values())),
          "signable", sum(map(len, sg.values())), flush=True)

unsigned = pairwise = jointly = 0
examples = []
for h, ks in U[0, 1].items():
    for k in ks:
        for j in U[0, 2][h] & U[1, 2][k]:
            unsigned += 1
            if k not in S[0, 1][h] or j not in S[0, 2][h] or j not in S[1, 2][k]:
                continue
            pairwise += 1
            if basis((*S[0, 1][h][k], *S[0, 2][h][j], *S[1, 2][k][j])) is not None:
                jointly += 1
                if len(examples) < 30:
                    examples.append(tuple(hex(seeds[q][a][0][0][0])
                                          for q, a in enumerate((h, k, j))))
print("triples: unsigned / all pairs signable / jointly signable:",
      unsigned, pairwise, jointly)
print("first jointly signable triples as seed edge masks:", examples)
```
