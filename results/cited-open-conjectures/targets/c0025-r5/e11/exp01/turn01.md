```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import lcm
from operator import itemgetter
from random import Random
from array import array
from sympy.combinatorics import Permutation, PermutationGroup

# Construct the 100 common neighbors directly as the neighborhood of one
# triangle in the unitary-triangle model of the G2(4) graph.
def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a = (a << 1) ^ (0x13 if a & 8 else 0)
        b >>= 1
    return c

M = [[mul(a, b) for b in range(16)] for a in range(16)]
bar = [M[M[a][a]][M[a][a]] for a in range(16)]
pts = ([(1, x, y) for x in range(16) for y in range(16)]
       + [(0, 1, y) for y in range(16)] + [(0, 0, 1)])
polar = [[(M[x][bar[a]] ^ M[y][bar[b]] ^ M[z][bar[c]]) == 0
          for a, b, c in pts] for x, y, z in pts]
iso = [i for i in range(len(pts)) if polar[i][i]]
noniso = [i for i in range(len(pts)) if not polar[i][i]]
side = {i: sum(1 << r for r, u in enumerate(iso) if polar[i][u])
        for i in noniso}
tri = []
for i in noniso:
    for j, k in combinations([j for j in noniso if j > i and polar[i][j]], 2):
        if polar[j][k]:
            tri.append(side[i] | side[j] | side[k])
assert len(iso) == 65 and len(set(tri)) == len(tri) == 416
assert all(t.bit_count() == 15 for t in tri)
V = [t for t in tri if (t & tri[0]).bit_count() == 3]
assert len(V) == 100
A = [sum(1 << j for j, u in enumerate(V) if (t & u).bit_count() == 3)
     for t in V]
assert all(a.bit_count() == 36 for a in A)
assert all((A[i] & A[j]).bit_count() == (14 if A[i] >> j & 1 else 12)
           for i, j in combinations(range(100), 2))

# Find automorphisms by simultaneous equitable partition refinement.
rng = Random(24100)
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def buckets(s, cells):
    out = {}
    for i in bits(s):
        key = tuple((A[i] & c).bit_count() for c in cells)
        out[key] = out.get(key, 0) | (1 << i)
    return out

def isom(part):
    while True:
        left, right = zip(*part)
        refined = []
        for s, t in part:
            if s.bit_count() == 1:
                refined.append((s, t))
                continue
            d, e = buckets(s, left), buckets(t, right)
            if d.keys() != e.keys() or any(
                d[k].bit_count() != e[k].bit_count() for k in d
            ):
                return None
            refined.extend((v, e[k]) for k, v in d.items())
        if len(refined) == len(part):
            break
        part = refined
    if len(part) == 100:
        p = [0] * 100
        for s, t in part:
            p[s.bit_length()-1] = t.bit_length()-1
        if all(sum(1 << p[j] for j in bits(A[i])) == A[p[i]]
               for i in range(100)):
            return p
        return None
    h = min((i for i, (s, t) in enumerate(part) if s.bit_count() > 1),
            key=lambda i: part[i][0].bit_count())
    s, t = part[h]
    b = s & -s
    choices = list(bits(t))
    rng.shuffle(choices)
    for j in choices:
        c = 1 << j
        p = isom(part[:h] + [(b, c), (s ^ b, t ^ c)] + part[h+1:])
        if p is not None:
            return p
    return None

def autom():
    full = (1 << 100) - 1
    return Permutation(isom([(full, full)]))

# Aut(Hall-Janko graph) = J2:2, so commutators belong to J2.
gens = []
G = None
while G is None or G.order() != 604800:
    a, b = autom(), autom()
    c = (~a) * (~b) * a * b
    if G is None or not G.contains(c):
        gens.append(c)
        G = PermutationGroup(gens)
        assert 604800 % G.order() == 0
assert G.is_transitive()
print("J2 generators (hex images of 0,...,99):",
      [bytes(g.array_form).hex() for g in gens], flush=True)

# Enumerate all elements, then partition them into actual J2-conjugacy
# classes. A word lists generator numbers in order of application.
ident = bytes(range(100))
tables = [bytes(g.array_form) + bytes(range(100, 256)) for g in gens]
inverses = [itemgetter(*((~g).array_form)) for g in gens]
elts, remaining, parent = [ident], {ident}, array("I", [0])
for i, p in enumerate(elts):
    for j, table in enumerate(tables):
        q = p.translate(table)
        if q not in remaining:
            remaining.add(q)
            elts.append(q)
            parent.append(len(gens)*i + j)
assert len(elts) == 604800

rows = []
for i, p in enumerate(elts):
    if p not in remaining:
        continue
    word = []
    k = i
    while k:
        k, j = divmod(parent[k], len(gens))
        word.append(j+1)
    word.reverse()
    orbit = [p]
    remaining.remove(p)
    for x in orbit:
        for table, inv in zip(tables, inverses):
            y = bytes(inv(x.translate(table)))
            if y in remaining:
                remaining.remove(y)
                orbit.append(y)
    cycles = Counter()
    unseen = set(range(100))
    while unseen:
        u = next(iter(unseen))
        n = 0
        while u in unseen:
            unseen.remove(u)
            n += 1
            u = p[u]
        cycles[n] += 1
    f = sum(u == v for u, v in enumerate(p))
    assert f == cycles[1]
    rows.append((lcm(*cycles), len(orbit), f, sorted(cycles.items()), word))

assert not remaining
N = len(elts)
assert sum(s for _, s, _, _, _ in rows) == N
assert sum(s*f for _, s, f, _, _ in rows) == N
assert sum(s*f*f for _, s, f, _, _ in rows) == 3*N
print("order | centralizer | class size | fixed points | cycle counts | word")
for o, s, f, cyc, word in sorted(rows):
    print(o, N//s, s, f, cyc, word, sep=" | ")
D = sum(s for _, s, f, _, _ in rows if f == 0)
print("D =", D, "|J2| =", N, "delta =", Fraction(D, N),
      "325D-89|J2| =", 325*D-89*N)
```
