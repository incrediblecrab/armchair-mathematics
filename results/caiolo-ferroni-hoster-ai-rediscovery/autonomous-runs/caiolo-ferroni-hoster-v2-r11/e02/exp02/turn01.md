```python
from collections import Counter
from fractions import Fraction
from math import comb
import sympy as sp

t = sp.Symbol("t")

def free_flags(r, ranks):
    if not ranks:
        return 1
    # Counts ending at one fixed partial transversal or union of full pairs.
    i = ranks[0]
    a, b = 1, int(i >= 2)
    for j in ranks[1:]:
        a, b = (comb(j, i) * a,
                comb(j - 1, i) * 2**i * a + comb(j - 1, i - 1) * b)
        i = j
    return comb(r, i) * 2**i * a + comb(r, i - 1) * b

def subset_flags(n, ranks):
    count = 1
    for j in reversed(ranks):
        count *= comb(n, j)
        n = j
    return count

def gamma(r, flags):
    beta = flags.copy()
    for i in range(r - 1):
        bit = 1 << i
        for mask in range(len(beta)):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    full = len(beta) - 1
    g = [0] * ((r - 1) // 2 + 1)
    for s in range(1 << (r - 2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    return g

def variations(signs):
    nonzero = [s for s in signs if s]
    return sum(a != b for a, b in zip(nonzero, nonzero[1:]))

def sturm_negative(coeffs):
    p = sp.Poly.from_list(coeffs[::-1], t, domain=sp.QQ)
    q = p.sqf_part()
    chain = q.sturm()
    left = [sp.sign(f.LC()) * (-1)**f.degree() for f in chain]
    right = [sp.sign(f.eval(0)) for f in chain]
    assert p.eval(0) != 0
    return p.degree(), q.degree(), variations(left) - variations(right)

def eval_sign(coeffs, z):
    value = 0
    for c in reversed(coeffs):
        value = value * z + c
    return (value > 0) - (value < 0)

def common_separators(a, b):
    # Alternating endpoint signs at common rational points certify the whole line segment.
    d = len(a) - 1
    for factors in [(1,), (1, Fraction(3, 2)), tuple(Fraction(k, 16) for k in range(16, 32))]:
        grid = sorted({-Fraction(2)**e * f for e in range(-30, 21) for f in factors})
        last = (-1)**d
        cuts = []
        for z in grid:
            if eval_sign(a, z) == eval_sign(b, z) == -last:
                cuts.append(z)
                last = -last
                if len(cuts) == d - 1:
                    return [str(z) for z in cuts]
    return None

total = 0
for r in range(5, 13):
    base, slope = [], []
    for mask in range(1 << (r - 1)):
        ranks = [j for j in range(1, r) if mask & (1 << (j - 1))]
        base.append(free_flags(r, ranks))
        change = 0
        if ranks and ranks[-1] == r - 1:
            lower = ranks[:-1]
            change = subset_flags(r, lower) - r * subset_flags(r - 1, lower)
        slope.append(change)

    a, v = gamma(r, base), gamma(r, slope)
    assert v[0] == -1
    limit = 1 << (r - 1)
    endpoint = [c + limit * e for c, e in zip(a, v)]
    hist = Counter()
    first_hit = None
    for h in range(limit + 1):
        g = [c + h * e for c, e in zip(a, v)]
        assert all(c > 0 for c in g)
        deg, sqdeg, nneg = sturm_negative(g)
        hist[deg, sqdeg, nneg] += 1
        if nneg < sqdeg and first_hit is None:
            first_hit = (r, h, g, sqdeg, nneg)
    total += sum(hist.values())
    print("r =", r, "G0 =", a, "delta =", v, flush=True)
    print("  (degree, square-free degree, negative roots):", dict(hist),
          "first hit:", first_hit, "common cuts:", common_separators(a, endpoint), flush=True)
print("Total integer parameters tested:", total)
```
