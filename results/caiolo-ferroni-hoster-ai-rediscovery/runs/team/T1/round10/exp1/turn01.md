```python
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb, factorial, gcd, prod
import sympy as sp

y = sp.Symbol("y")

@cache
def decreasing(block):
    p, total = F(1), 0
    for rate in block:
        total += rate
        p *= F(rate, total)
    return p

@cache
def patterns(r):
    return [(s, tuple(i + 1 for i in range(r - 2) if s >> i & 1))
            for s in range(1 << (r - 2)) if not (s & (s << 1))]

def row(a):
    r, n = len(a), sum(a)
    scale = factorial(n)
    subset = {}
    g = [0] * ((r - 1) // 2 + 1)
    for s, cuts in patterns(r):
        bounds = (0,) + cuts + (r,)
        p = prod(decreasing(a[i:j]) for i, j in zip(bounds, bounds[1:]))
        count = p * scale
        assert count.denominator == 1
        subset[s] = int(count)
        t, exact = s, 0
        while True:
            exact += (-1)**((s ^ t).bit_count()) * subset[t]
            if t == 0:
                break
            t = (t - 1) & s
        assert exact > 0
        g[len(cuts)] += exact
    return tuple(g)  # n! W_a(t), ascending powers

assert row((1,) * 6) == (1, 52, 136)
assert row((1,) * 7) == (1, 114, 720, 272)
assert row((1, 1, 2)) == (6, 10)  # U_{3,4}: 12 flags, G=3+5t

@cache
def isolate(primitive):
    signed = [(-1)**i * v for i, v in enumerate(primitive)]
    p = sp.Poly.from_list(signed[::-1], y, domain=sp.ZZ)
    return tuple((F(lo), F(hi), m) for (lo, hi), m in
                 p.intervals(eps=sp.Rational(1, 10**8)))

def cut_between(lo, hi):
    for den in range(1, 10001):
        x = F((lo * den).__floor__() + 1, den)
        if x < hi:
            return x
    return (lo + hi) / 2

def examine(label, data):
    if not data:
        return
    d = len(data[0][2])
    cuts, failures = [], []
    for j in range(d - 1):
        left = max(data, key=lambda e: e[2][j][1])
        right = min(data, key=lambda e: e[2][j + 1][0])
        lo, hi = left[2][j][1], right[2][j + 1][0]
        if lo < hi:
            cuts.append(cut_between(lo, hi))
        else:
            cuts.append(None)
            definite = left[2][j][0] >= right[2][j + 1][1]
            failures.append((j + 1, "disjoint" if definite else "refine",
                             left[0], right[0],
                             tuple(map(str, left[2][j][:2])),
                             tuple(map(str, right[2][j + 1][:2]))))
    margins = []
    for j, x in enumerate(cuts, 1):
        if x is None:
            continue
        def margin(e):
            a, g, _ = e
            num = sum((-1)**(i+j) * c * x.numerator**i * x.denominator**(d-i)
                      for i, c in enumerate(g))
            return F(num, factorial(sum(a)) * x.denominator**d)
        minimum = min(map(margin, data))
        assert minimum > 0
        margins.append(str(minimum))
    print(label, "simple-negative rows", len(data),
          "cuts y=-t", tuple(map(str, cuts)), "min signed W", margins,
          "gap failures", failures, flush=True)

for r in (6, 7):
    pooled, bad = [], []
    for n in range(r, 16):
        good, bad_here = [], []
        for inner in combinations(range(2, n), r - 2):
            bounds = (0, 1) + inner + (n,)
            a = tuple(j - i for i, j in zip(bounds, bounds[1:]))
            g = row(a)
            rootbox = isolate(tuple(v // gcd(*g) for v in g))
            if len(rootbox) != len(g)-1 or any(m != 1 or lo < 0 for lo, hi, m in rootbox):
                bad_here.append((a, g, str(rootbox)))
            else:
                good.append((a, g, rootbox))
        assert len(good) + len(bad_here) == comb(n - 2, r - 2)
        if bad_here:
            print("exceptional rows", (r, n), len(bad_here), bad_here[:5], flush=True)
        examine((r, n), good)
        pooled.extend(good)
        bad.extend(bad_here)
    examine((r, "all n"), pooled)
    print("rank", r, "total", len(pooled) + len(bad), "exceptional", len(bad), flush=True)
```
