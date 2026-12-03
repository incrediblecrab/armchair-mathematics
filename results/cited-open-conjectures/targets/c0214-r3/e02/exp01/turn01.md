```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, factorial, prod
from fractions import Fraction
from operator import mul

B = 15
N = B * (B + 1) // 2
seed = (14, 11, 9, 6, 4, 1)
seed_mask = sum(1 << (p - 1) for p in seed)

# A mask records the positive parts, not the individual cells.
# Removing the end of row r shortens p to p-1, or removes p=1.
buckets = defaultdict(list)
parts = {}
for m in range(1 << B):
    lam = tuple(p for p in range(B, 0, -1) if m & (1 << (p - 1)))
    for r, p in enumerate(lam):
        if p == 1 or not (m & (1 << (p - 2))):
            src = m - (1 << max(0, p - 2))
            buckets[r, p].append((m, src))
    if (lam and 11 <= lam[0] <= 15
            and sum(a - b >= 2 for a, b in zip(lam, lam[1:])) >= 4):
        parts[m] = lam

# Sorting by (row, part length) processes actual cells in row-major order.
# Each inclusion of ideals then has exactly one such ordered sequence of additions.
edges = [edge for cell in sorted(buckets) for edge in buckets[cell]]
del buckets
masks = sorted(parts, key=lambda m: (m != seed_mask, sum(parts[m]), m))
assert masks[0] == seed_mask

g = [0] * (1 << B)
f = g.copy()
g[0] = 1
f[2] = 1  # bit 1 represents the single part 2
samples = []
zero = [0] * len(masks)
stair_den = prod(i + j - 1 for i in range(1, B + 1) for j in range(i, B + 1))

for k in range(N + 1):
    if k:
        for dst, src in edges:
            g[dst] += g[src]
            f[dst] += f[src]
    col = [g[m] for m in masks]
    prev = samples[-1] if k >= 1 else zero
    prev2 = samples[-2] if k >= 2 else zero
    # Compare the second difference with an independent row starting at mu=(2).
    assert all(f[m] == a - 2*b + c
               for m, a, b, c in zip(masks, col, prev, prev2)), k
    samples.append(col)
    if k in (1, 2, 3, N):
        assert g[-1] * stair_den == prod(
            k + i + j - 2 for i in range(1, B + 1) for j in range(i, B + 1)
        )

# Integer weights for N! times the derivative at x, on nodes 0,...,N.
def derivative_weights(x):
    weights = []
    for k in range(N + 1):
        p, dp = 1, 0
        for j in range(N + 1):
            if j != k:
                p, dp = p * (x - j), dp * (x - j) + p
        weights.append((-1)**(N-k) * comb(N, k) * dp)
    return weights

weights = [derivative_weights(x) for x in (0, -1, -2)]
den = factorial(N)

# Row j gives integer weights for d! [t^j] on nodes 0,...,d.
@lru_cache(maxsize=1)
def coefficient_weights(d):
    poly = [1]
    for k in range(d + 1):
        poly = [a - k*b for a, b in zip([0] + poly, poly + [0])]
    columns = []
    for k in range(d + 1):
        q = [0] * (d + 1)
        q[d] = 1
        for j in range(d - 1, -1, -1):
            q[j] = poly[j + 1] + k*q[j + 1]
        assert poly[0] == -k*q[0]
        s = (-1)**(d-k) * comb(d, k)
        columns.append([s*a for a in q])
    return list(zip(*columns))

stats = defaultdict(Counter)
patterns = defaultdict(Counter)
least = {}
least_derivatives = {}
neg_examples = 0

def sign(x):
    return "+" if x > 0 else "-" if x < 0 else "0"

for idx, m in enumerate(masks):
    lam = parts[m]
    b, d = lam[0], sum(lam) - 2
    G = [row[idx] for row in samples]
    deriv = [sum(map(mul, w, G)) for w in weights]
    lin = deriv[0] - 2*deriv[1] + deriv[2]
    F = [a - 2*c + e for a, c, e in zip(G, [0] + G, [0, 0] + G)]
    values = F[:d + 1]
    fac = factorial(d)
    co = [sum(map(mul, w, values)) for w in coefficient_weights(d)]
    assert co[0] == 0 and co[-1] > 0 and co[1]*den == lin*fac, lam
    extra = 0
    for a in reversed(co):
        extra = extra*(d + 1) + a
    assert extra == fac*F[d + 1], lam

    if m == seed_mask:
        print("seed", lam, "skew degree", d, "G(0..4)", G[:5], "F(0..4)", F[:5])
        print("seed G'(0),G'(-1),G'(-2):", *(Fraction(a, den) for a in deriv))
        print("seed linear:", Fraction(lin, den), flush=True)

    s = stats[b]
    s["shapes"] += 1
    s["linear " + sign(lin)] += 1
    s["positive nonconstant coefficients"] += sum(a > 0 for a in co[1:])
    s["zero nonconstant coefficients"] += sum(a == 0 for a in co[1:])
    s["negative coefficients"] += sum(a < 0 for a in co)
    patterns[b]["".join(map(sign, deriv))] += 1
    if b not in least or lin < least[b][0]:
        least[b] = (lin, lam)
        least_derivatives[b] = deriv
    if min(co) < 0:
        s["counterexamples"] += 1
        if neg_examples < 3:
            j = next(j for j, a in enumerate(co) if a < 0)
            print("COUNTEREXAMPLE lambda", lam, "mu (2,), degree", j,
                  "coefficient", Fraction(co[j], fac),
                  "derivatives", *(Fraction(a, den) for a in deriv), flush=True)
            print("certificate F(0..d):", values)
            neg_examples += 1

for b in sorted(stats):
    num, lam = least[b]
    print("width", b, dict(stats[b]), "derivative signs", dict(patterns[b]))
    print("  least linear", Fraction(num, den), "at", lam,
          "derivatives", *(Fraction(a, den) for a in least_derivatives[b]))
print("TOTAL", dict(sum(stats.values(), Counter())))
```
