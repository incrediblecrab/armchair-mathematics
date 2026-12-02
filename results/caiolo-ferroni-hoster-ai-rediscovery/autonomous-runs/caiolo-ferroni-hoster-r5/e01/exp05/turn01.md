```python
from itertools import product
from collections import Counter
from math import prod

def rank(a):
    parent = list(range(6))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i, n in enumerate(a):
        if n:
            parent[root(i)] = root((i + 1) % 6)
    vertices = Counter(root(i) for i in range(6))
    edges = Counter()
    for i, n in enumerate(a):
        edges[root(i)] += n
    return sum(min(v, edges[c]) for c, v in vertices.items())

R = {a: rank(a) for a in product(range(3), repeat=6)}
flats = sorted((a for a, r in R.items()
                if all(R[a[:i] + (n + 1,) + a[i+1:]] > r
                       for i, n in enumerate(a) if n < 2)), key=R.get)
print("Flat profiles by rank:", [sum(R[a] == r for a in flats) for r in range(7)])
assert flats[0] == (0,)*6 and flats[-1] == (2,)*6

# f[T][U] counts profile chains of internal ranks T that use a singleton
# in precisely the bundles U. Each lifts to prod(m_i for i in U) chains.
f = [[0]*64 for _ in range(32)]
up = [[(j, 1 << (R[b]-1), sum(1 << i for i in range(6) if b[i] == 1))
       for j, b in enumerate(flats) if R[a] < R[b] < 6
       and all(u <= v for u, v in zip(a, b))] for a in flats]
def visit(j, T, U):
    f[T][U] += 1
    for k, t, u in up[j]:
        visit(k, T | t, U | u)
visit(0, 0, 0)

h = [v[:] for v in f]
for i in range(5):
    for T in range(32):
        if T & (1 << i):
            h[T] = [a-b for a, b in zip(h[T], h[T ^ (1 << i)])]
stable = [S for S in range(16) if not (S & (S << 1))]
raw = [[sum(h[31 ^ S][U] for S in stable if S.bit_count() == k)
        for U in range(64)] for k in range(3)]

def gamma(m):
    mon = [prod(m[i] for i in range(6) if U >> i & 1) for U in range(64)]
    return tuple(sum(a*b for a, b in zip(g, mon)) for g in raw)

# Exact interpolation in y_i = m_i - 2 from the Boolean evaluation grid.
G = [list(gamma(tuple(2 + (U >> i & 1) for i in range(6)))) for U in range(64)]
for i in range(6):
    for U in range(64):
        if U & (1 << i):
            G[U] = [a-b for a, b in zip(G[U], G[U ^ (1 << i)])]

def orbit(U):
    return {sum(1 << ((s+d*i) % 6) for i in range(6) if U >> i & 1)
            for s in range(6) for d in (-1, 1)}
print("Shifted gamma coefficients: representative mask, orbit size, (g0,g1,g2)")
for U in range(64):
    O = orbit(U)
    assert all(G[V] == G[U] for V in O)
    if U == min(O):
        print(U, len(O), tuple(G[U]))

# Base-three exponent encoding gives ordinary polynomial multiplication
# without collisions: each exponent in the product is 0, 1, or 2.
key = [sum(3**i for i in range(6) if U >> i & 1) for U in range(64)]
D = [0]*729
for U, (a, b, c) in enumerate(G):
    for V, (e, f1, g) in enumerate(G):
        D[key[U]+key[V]] += b*f1 - 4*a*g
print("Delta coefficients: positive, zero, negative, constant, least positive, largest:",
      sum(x > 0 for x in D), D.count(0), sum(x < 0 for x in D),
      D[0], min((x for x in D if x > 0), default=None), max(D))
print("Delta as polynomial in y6 with other multiplicities 2, ascending:",
      [D[k*3**5] for k in range(3)])
for m in [(2,)*6, (3,3,2,2,2,2), (3,2,2,3,2,2), (3,)*6]:
    a,b,c = gamma(m)
    print("m, gamma, Delta:", m, (a,b,c), b*b-4*a*c)

# Look also for a short certificate: one negative rational argument where
# the gamma polynomial is strictly negative throughout the whole orthant.
for q in range(1, 65):
    C = [q*q*a - q*b + c for a,b,c in G]
    if C[0] < 0 and max(C) <= 0:
        print("Common separator -1/q: q, constant, min, max, zero count:",
              q, C[0], min(C), max(C), C.count(0))
        break
```
