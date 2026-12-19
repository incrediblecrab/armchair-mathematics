```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import gcd, lcm

E = [tuple(int(i == j) for j in range(4)) for i in range(4)]
U = E + [tuple(x + s*y for x, y in zip(E[i], E[j]))
         for i, j in combinations(range(4), 2) for s in (1, -1)]
U += [(1,) + v for v in product((1, -1), repeat=3)]
fixed = (0, 10, 12, 14)
free = [i for i in range(24) if i not in fixed]
masks = [()] + list(combinations(free, 2))

def dot(a, b):
    return sum(x*y for x, y in zip(a, b))

def primitive(v):
    g = gcd(*v)
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x//g for x in v)

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])

def points(h):
    den = [dot(p, h) for p in U]
    D = lcm(*(abs(x) for x in den if x))
    return {i: tuple(a*(D//d) for a in U[i][1:])
            for i, d in enumerate(den) if d}, D

charts = {primitive((2, -r-s+t, -r+s-t, r-s-t))
          for r, s, t in product((-2, -1, 1, 2), repeat=3)}
assert len(charts) == 64
types = Counter(tuple(sorted(map(abs, h), reverse=True)) for h in charts)
print("chart orbits under signed coordinate permutations: h, charts in list, points at infinity")
for h, mult in sorted(types.items()):
    print(h, mult, sum(dot(p, h) == 0 for p in U))

# For each relevant orbit, find disjoint pairs and integer normals.
# Each normal has just one equal pair of dot products on all finite rays.
# With z rays already at infinity, only 2-z additional rays can be deleted.
for h in sorted(types):
    P, D = points(h)
    z = 24-len(P)
    if z > 2:
        continue
    cert = []
    used = set()
    for R in range(1, 40):
        shell = (u for u in product(range(-R, R+1), repeat=3)
                 if max(map(abs, u)) == R and primitive(u) == u)
        for u in sorted(shell, key=lambda a: (sum(map(abs, a)), a)):
            fibers = defaultdict(list)
            for i, p in P.items():
                fibers[dot(p, u)].append(i)
            if len(fibers) != len(P)-1:
                continue
            value, pair = next((v, a) for v, a in fibers.items() if len(a) == 2)
            if not used.isdisjoint(pair):
                continue
            cert.append((u, tuple(pair), value, len(fibers)))
            used.update(pair)
            if len(cert) == 3-z:
                break
        if len(cert) == 3-z:
            break
    assert len(cert) == 3-z
    print("orbit certificate: h", h, "infinite indices", sorted(set(range(24))-P.keys()),
          "scale", D, "(normal, unique pair, scaled common value, finite m)", cert)

# Independent recount of the local three-direction filter by quotient fibers.
finite = Counter()
local = Counter()
oddmin = Counter()
for h in sorted(charts):
    P, D = points(h)
    if len(P) < 22:
        continue
    partitions = []
    for j in fixed[1:]:
        d = tuple(a-b for a, b in zip(P[j], P[0]))
        blocks = defaultdict(set)
        for i, p in P.items():
            blocks[cross(d, p)].add(i)
        partitions.append(list(blocks.values()))
    for m in masks:
        M = set(m)
        if len(P.keys() - M) != 24-len(m):
            continue
        finite[m] += 1
        counts = [sum(bool(block-M) for block in partition) for partition in partitions]
        local[m] += all(n % 2 == 0 for n in counts)
print("local parity distribution (surviving charts: number of two-deletion masks)",
      sorted(Counter(local[m] for m in masks[1:]).items()))
assert all(finite[m] == 12+6*len(set(m) & {11, 13, 15}) for m in masks)
print("finite charts per mask = 12 + 6*number of deleted indices in {11,13,15}")
print("local three-parity counts by mask; upper triangular, hexadecimal digits")
print("free indices:", free)
for a in free[:-1]:
    print(a, "".join(format(local[(a,b)], "X") for b in free if b > a))
print("empty mask:", finite[()], local[()])
```
