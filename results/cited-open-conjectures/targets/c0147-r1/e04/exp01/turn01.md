```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb

targets = ((2, 3), (3, 2), (3, 3))

def removal_layers(shape):
    layers = [{shape}]
    for _ in range(3):
        layer = set()
        for p in layers[-1]:
            for i, x in enumerate(p):
                if x > (p[i + 1] if i + 1 < len(p) else 0):
                    layer.add(p[:i] + (x - 1,) + p[i + 1:])
        layers.append(layer)
    return layers

def cell_indices(mu, dual):
    return [w - j + (1 if dual else 3)
            + 3 * sum(z >= j for z in mu[i + 1:])
            for i, w in enumerate(mu) for j in range(1, w + 1)]

def psi_factors(outer, inner):
    # Macdonald P horizontal-strip branching: at t=q^3,
    # f(q^e) = 1/((1-q^(e+1))(1-q^(e+2))).
    c = Counter()
    for j in range(len(inner)):
        assert outer[j] >= inner[j] >= outer[j + 1]
        for i in range(j + 1):
            for h in (1, 2):
                b = 3 * (j - i) + h
                c[b + outer[i] - inner[j]] += 1
                c[b + inner[i] - outer[j + 1]] += 1
                c[b + inner[i] - inner[j]] -= 1
                c[b + outer[i] - outer[j + 1]] -= 1
    return c

def times_factors(src, factors):
    # Exact modulo q^len(src); all denominators have constant term 1.
    z = src.copy()
    for s, m in factors.items():
        assert s > 0
        if m > 0:
            for _ in range(m):
                for d in range(len(z) - 1, s - 1, -1):
                    z[d] -= z[d - s]
        elif m < 0:
            for _ in range(-m):
                for d in range(s, len(z)):
                    z[d] += z[d - s]
    return z

def scan(a):
    lam = (a + 3, a + 2, a + 1, 5, 4, 3, 2, 1)
    n = sum(lam)
    B = (3*a + 6, 12, 3)
    shapes = {(u, v): (B[0] - u, B[1] + u - v, B[2] + v)
              for u, v in product(range(4), repeat=2)}
    assert all(x >= y >= z for x, y, z in shapes.values())
    degrees = {p: sum(s - 1 for s in cell_indices(shapes[p], False))
               for p in targets}
    limit = max(degrees.values()) + 12

    # Pack only nonnegative tableau counts. Even the whole shape has
    # at most 9^n fillings, so polynomial products/sums have no carries.
    bits = 4*n + 1
    Q = 1 << bits
    mask = Q - 1
    zero = (0,) * len(lam)

    @cache
    def skew(outer, inner, r):
        if any(x < y for x, y in zip(outer, inner)):
            return 0
        if any(x > y for x, y in zip(outer[r:], inner)):
            return 0
        if r == 1:
            return 1
        ranges = []
        for i, x in enumerate(outer):
            lo = max(inner[i], outer[i + 1] if i + 1 < len(outer) else 0)
            hi = min(x, inner[i - r + 1]) if i >= r - 1 else x
            ranges.append(range(lo, hi + 1))
        size = sum(outer)
        return sum(skew(mid, inner, r - 1)
                   << (bits * (r - 1) * (size - sum(mid)))
                   for mid in product(*ranges))

    first = removal_layers(lam[:3] + zero[3:])
    second = removal_layers(lam[:6] + zero[6:])
    A = {}
    raw = {}
    for (u, v), g in shapes.items():
        packed = sum(skew(tau, zero, 3) * skew(theta, tau, 3)
                     * skew(lam, theta, 3)
                     for tau in first[u] for theta in second[v])
        if (u, v) == (0, 0):
            assert packed == Q**(3*a + 15) * (1 + Q)**6 * (1 + Q**2)**3
        f = [(packed >> (bits*d)) & mask for d in range(2*n + 1)]
        assert packed >> (bits * len(f)) == 0
        f.extend([0] * (limit + 1 - len(f)))
        raw[u, v] = f.copy()

        # Subtract each strictly dominating P_nu. Its monomial weight
        # at g comes from the two interlacings nu > eta > (g[0],).
        for (i, j), src in A.items():
            if i > u or j > v:
                continue
            nu = shapes[i, j]
            for h in range(nu[1], nu[0] + 1):
                l = g[0] + g[1] - h
                if not (nu[1] >= l >= nu[2] and h >= g[0] >= l):
                    continue
                eta = (h, l)
                c = psi_factors(nu, eta)
                c.update(psi_factors(eta, (g[0],)))
                sub = times_factors(src, c)
                f = [x - y for x, y in zip(f, sub)]
        A[u, v] = f

    print("a =", a, "boundary control passed", flush=True)
    total = Counter()
    for p in targets:
        mu = shapes[p]
        c = Counter(cell_indices(mu, True))
        c[1] -= n
        poly = times_factors(A[p], c)
        D = degrees[p]
        assert not any(poly[D + 1:])
        poly = poly[:D + 1]
        assert poly == poly[::-1]
        nz = [d for d, x in enumerate(poly) if x]
        neg = [(d, x) for d, x in enumerate(poly) if x < 0]
        pos = sum(x > 0 for x in poly)
        total.update(positive=pos, zero=D + 1 - len(nz), negative=len(neg))
        lo = nz[0] if nz else None
        print(" (u,v) =", p, "mu =", mu, "D =", D,
              "support bounds =", (lo, nz[-1]) if nz else None,
              "internal zeros =", nz[-1] - lo + 1 - len(nz) if nz else 0,
              "first four =", poly[lo:lo + 4] if nz else [],
              "raw monomial at leading degree =", raw[p][lo] if nz else None,
              "positive count =", pos, "negative count =", len(neg),
              "first negative =", neg[:1], flush=True)
    skew.cache_clear()
    return total

totals = Counter()
for a in range(4, 8):
    totals.update(scan(a))
print("ALL TWELVE:", dict(totals))
```
