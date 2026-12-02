```python
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb, gcd, prod

N = 24
threshold = F(89, 325)

# An orbit of x -> x^(-2) of length l has determinant equal to the
# product of its roots. A shorter orbit repeated l/e times contributes
# its determinant raised to l/e.
orbits = {}
for l in range(1, N + 1):
    fixed = [(2**l - (-1)**l) // 3] * 3
    for e, counts in orbits.items():
        if l % e == 0:
            for r, count in enumerate(counts):
                fixed[(l // e * r) % 3] -= e * count
    assert all(x >= 0 and x % l == 0 for x in fixed)
    orbits[l] = [x // l for x in fixed]

@cache
def extend(mask, step, cap):
    result = mask
    for j in range(1, cap + 1):
        result |= mask << (step * j)
    return result

# States: ambient dimension, determinant exponent mod 3, attainable
# isotropic dimensions (bit mask). Weights are relative to |U_n(2)|.
dp = {(0, 0, 1): F(1)}
for l, counts in orbits.items():
    limit = N // l
    Q = 2**l
    step = l if l % 2 else l // 2
    cap = [m // 2 if l % 2 else m for m in range(limit + 1)]

    # Unipotent count divided by order of U_m(Q) or GL_m(Q).
    weight = [F(1)]
    for m in range(1, limit + 1):
        weight.append(weight[-1] * F(Q**(m - 1), Q**m - (-1)**(l*m)))

    for r, count in enumerate(counts):
        if not count:
            continue
        # Choose h distinct occupied orbits of this (length, determinant)
        # type, then assign positive multiplicities to the chosen orbits.
        powers = {(0, 0): F(1)}
        factor = defaultdict(F)
        for h in range(1, min(count, limit) + 1):
            nxt = defaultdict(F)
            for (s, c), v in powers.items():
                for m in range(1, limit - s + 1):
                    nxt[s + m, c + cap[m]] += v * weight[m]
            powers = nxt
            choices = comb(count, h)
            for key, v in powers.items():
                factor[key] += choices * v

        terms = sorted((l*s, r*s % 3, c, v) for (s, c), v in factor.items())
        new = dp.copy()
        for (n, det, mask), v in dp.items():
            for dim, dr, c, w in terms:
                if n + dim > N:
                    break
                key = (n + dim, (det + dr) % 3, extend(mask, step, c))
                new[key] = new.get(key, 0) + v*w
        dp = new

mass = defaultdict(F)
miss = defaultdict(F)
for (n, r, mask), v in dp.items():
    mass[n, r] += v
    if r == 0:
        for k in range(1, n // 2 + 1):
            if not (mask >> k) & 1:
                miss[n, k] += 3*v

assert all(mass[n, r] == F(1, 3) for n in range(1, N + 1) for r in range(3))
assert miss[4, 1] == F(19, 45)
assert miss[6, 1] == F(4453, 10395)
grid = {(n, k): miss[n, k] for n in range(4, N + 1) for k in range(2, n//2 + 1)}
def psu_order(n):
    return (2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(2, n+1))
            // gcd(n, 3))
assert all((v * psu_order(n)).denominator == 1 for (n, k), v in grid.items())

best = min(grid.values())
print("line check:", miss[4, 1])
print("grid size:", len(grid), "minimum:", best, "margin:", best-threshold)
for (n, k), v in grid.items():
    if v == best:
        print("minimizer:", n, k, "derangements:", v * psu_order(n), "order:", psu_order(n))
print("below threshold:", [(key, str(v)) for key, v in grid.items() if v < threshold])
print("smallest distinct values:")
for v in sorted(set(grid.values()))[:5]:
    print(v, [key for key, x in grid.items() if x == v])
print("n | minimizing k | row minimum | maximal-space proportion (decimals for trend)")
for n in range(4, N + 1):
    row = {k: grid[n, k] for k in range(2, n//2 + 1)}
    v = min(row.values())
    print(n, [k for k in row if row[k] == v], f"{float(v):.9f}", f"{float(row[n//2]):.9f}")
```
