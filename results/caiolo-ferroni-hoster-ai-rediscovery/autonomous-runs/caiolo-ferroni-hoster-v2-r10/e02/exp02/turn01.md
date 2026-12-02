```python
from fractions import Fraction
from itertools import product
from math import comb, prod

N = (0b000011, 0b001110, 0b011100, 0b111000, 0b100001)
cap = tuple(n.bit_count() for n in N)
grid = (3, 8, 64, 512)

# A matching uses at most cap[i] elements of class i. In a flat,
# coordinate cap[i] therefore denotes the entire class, regardless of size.
profiles = list(product(*(range(k + 1) for k in cap)))
covers = [(J.bit_count(), tuple(i for i, n in enumerate(N) if n & ~J))
          for J in range(64)]
rank = {u: min(k + sum(u[i] for i in outside) for k, outside in covers)
        for u in profiles}
flats = sorted((u for u in profiles
                if all(rank[u[:i] + (v + 1,) + u[i+1:]] > rank[u]
                       for i, v in enumerate(u) if v < cap[i])),
               key=lambda u: (rank[u], u))
r = [rank[u] for u in flats]
top = len(flats) - 1
assert flats[0] == (0,) * 5 and flats[top] == cap and r[top] == 6
pairs = [(i, j) for j, w in enumerate(flats) for i in range(j)
         if all(a <= b for a, b in zip(flats[i], w))]
print("Flat profiles by rank:", [r.count(k) for k in range(7)])

def compute(a, b, c):
    m = (a, b, 3, c, 2)
    U = [tuple(n if v == k else v for n, k, v in zip(m, cap, u))
         for u in flats]
    orbit = [prod(comb(n, v) for n, v in zip(m, u)) for u in U]
    above = [[] for _ in U]
    below = [[] for _ in U]
    for i, j in pairs:
        u, w = U[i], U[j]
        up = prod(comb(n-p, q-p) for n, p, q in zip(m, u, w))
        down = prod(comb(q, p) for p, q in zip(u, w))
        assert orbit[i] * up == orbit[j] * down
        above[i].append((j, up))
        below[j].append((i, down))

    # Count flags upward and perform Boolean Mobius inversion (Theorem 4.9).
    flags = [{} for _ in U]
    for i in reversed(range(top)):
        f = {0: 1}
        for j, up in above[i]:
            if j == top:
                continue
            bit = 1 << (r[j] - 1)
            for mask, count in flags[j].items():
                s = mask | bit
                f[s] = f.get(s, 0) + up * count
        flags[i] = f
    beta = [flags[0].get(mask, 0) for mask in range(32)]
    for bit in (1, 2, 4, 8, 16):
        for mask in range(32):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0, 0, 0]
    for S in range(16):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[31 ^ S]

    # Independent downward-weighted incidence calculation from Definitions
    # 2.4, 2.8, 3.1. Write Z(s)_ij = down_ij * s^(r[j]-r[i]).
    # K = Z(-x)^(-1) Z(-1); H* = L^(-1) Z(-x), where
    # L = (x Z(-x) - Z(-1))/(x-1). Solve row * L = e_bottom.
    # Six distinct integer evaluations determine the degree-at-most-five H*.
    for x in (0, 1, -1, 2, -2, 3):
        L = [(-1)**d * sum(x**k for k in range(d+1)) for d in range(7)]
        row = [1] + [0] * top
        for j in range(1, top+1):
            row[j] = -sum(row[i] * down * L[r[j]-r[i]]
                          for i, down in below[j])
        h = sum(y * n * (-x)**(6-d) for y, n, d in zip(row, orbit, r))
        assert h == sum(v * x**k * (1+x)**(5-2*k) for k, v in enumerate(g)), \
               ((a, b, c), x, h, g)
    return tuple(g)

results = {}
for p in product(grid, repeat=3):
    g0, g1, g2 = g = compute(*p)
    D = g1*g1 - 4*g0*g2
    results[p] = (Fraction(D, g1*g1), g, D)

print("Triples checked:", len(results))
print("Minimum of each gamma coefficient:",
      tuple(min(v[1][k] for v in results.values()) for k in range(3)))
print("Discriminant counts (negative, zero, positive):",
      tuple(sum((D > 0) - (D < 0) == s for _, _, D in results.values())
            for s in (-1, 0, 1)))
for label, op in (("minimum", min), ("maximum", max)):
    value = op(v[0] for v in results.values())
    for p, (ratio, g, D) in results.items():
        if ratio == value:
            print(label, "parameters", p, "gamma", g, "D", D,
                  "D/g1^2", ratio, "approx", float(ratio))
for axis in range(3):
    diffs = []
    for p, (ratio, _, _) in results.items():
        k = grid.index(p[axis])
        if k+1 < len(grid):
            q = p[:axis] + (grid[k+1],) + p[axis+1:]
            diffs.append(results[q][0] - ratio)
    print("Increasing", "abc"[axis], "normalized discriminant falls/equal/rises:",
          tuple(sum((d > 0) - (d < 0) == s for d in diffs) for s in (-1, 0, 1)))
for p, (ratio, g, D) in results.items():
    if D <= 0:
        print("Candidate or collision:", p, g, D)
```
