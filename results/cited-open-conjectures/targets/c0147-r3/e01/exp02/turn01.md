```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
import sympy as sp

q = sp.Symbol("q")
B = 1 << 96
# Only final constant terms are decoded. Each signed coefficient is bounded
# by (# unrestricted fillings) * (# choices of terms from the 18 W factors).
assert 2 * 9**18 * 2**18 < B

def decode(v, degree_bound):
    coeff = []
    for _ in range(degree_bound + 1):
        r = v % B
        if r > B // 2:
            r -= B
        coeff.append(r)
        v = (v - r) // B
    assert v == 0
    return sp.Poly.from_list(coeff[::-1], q, domain=sp.ZZ)

# Set y3=1: homogeneity determines its exponent from the other two.
Y = [(1, 0), (0, 1), (0, 0)]
W = {(0, 0): 1}
for i in range(3):
    for j in range(3):
        if i == j:
            continue
        dx, dy = (Y[i][u] - Y[j][u] for u in range(2))
        for a in range(3):
            new = defaultdict(int, W)
            for (x, y), v in W.items():
                new[x + dx, y + dy] -= B**a * v
            W = dict(new)
den = decode(W[0, 0], 18)
assert den.eval(0) == 6 and den.eval(1) == 1680

E = [{} for _ in range(10)]
E[0][0, 0] = 1
for dx, dy in Y:
    for a in range(3):
        for r in range(9, 0, -1):
            for (x, y), v in E[r - 1].items():
                key = (x + dx, y + dy)
                E[r][key] = E[r].get(key, 0) + B**a * v

@cache
def eprod(parts):
    if not parts:
        return E[0]
    out = defaultdict(int)
    for (x, y), v in eprod(parts[:-1]).items():
        for (u, w), c in E[parts[-1]].items():
            out[x + u, y + w] += v * c
    return dict(out)

@cache
def ect(h, parts):
    f = eprod(parts)
    return sum(c * f.get((h - x, h - y), 0) for (x, y), c in W.items())

@cache
def raw(h, lam):
    assert sum(lam) == 3*h
    m = lam[0]
    cols = [sum(x > j for x in lam) for j in range(m)]
    terms = Counter()
    for p in permutations(range(m)):
        idx = [cols[i] - i + p[i] for i in range(m)]
        if min(idx) < 0 or max(idx) > 9:
            continue
        inv = sum(p[i] > p[j] for i in range(m) for j in range(i+1, m))
        parts = tuple(sorted((r for r in idx if r), reverse=True))
        terms[parts] += (-1)**inv
    v = sum(c * ect(h, parts) for parts, c in terms.items() if c)
    return decode(v, 6*h + 18)

@cache
def bracket(r):
    return sp.Poly.from_list([1]*r, q, domain=sp.ZZ)

@cache
def cells(h, shift):
    return sp.prod(bracket(a + shift + 3*l) for l in range(3) for a in range(h))

def normalized(h, lam):
    num = raw(h, lam) * cells(h, 1)
    out = num.exquo(den).set_domain(sp.ZZ)
    assert out * den == num
    return out

def partitions(n, length, cap):
    if length == 0:
        if n == 0:
            yield ()
        return
    for a in range(min(cap, n-length+1), (n+length-1)//length - 1, -1):
        for tail in partitions(n-a, length-1, a):
            yield (a,) + tail

seed = (3,3,2,2,2,1,1,1)
seedpoly = normalized(5, seed)
assert raw(5, seed) == sp.Poly(q**3, q) * raw(4, (3,2,2,2,1,1,1))
assert raw(5, (2,)*7 + (1,)).is_zero
assert normalized(5, (5,5,5)) == cells(5, 3)
print("CT(W) =", sp.factor(den.as_expr()))
print("seed signed CT =", sp.factor(raw(5, seed).as_expr()))
print("seed normalized ascending nonzero edge terms =", 
      sorted(seedpoly.terms())[:4], sorted(seedpoly.terms())[-4:])
print("seed normalized at q=1 =", seedpoly.eval(1))
print("seed complement, zero control, and diagonal normalization: exact matches")

for h in (4, 5, 6):
    shapes = list(partitions(3*h, 8, h))
    assert len(shapes) == len(set(shapes))
    zeros, negative, spans = [], [], []
    positives = gaps = 0
    minpos = None
    for lam in shapes:
        f = normalized(h, lam)
        if f.is_zero:
            zeros.append(lam)
            continue
        coeff = [int(x) for x in reversed(f.all_coeffs())]
        lo = next(i for i, x in enumerate(coeff) if x)
        spans.append((lo, len(coeff)-1))
        gaps += coeff[lo:].count(0)
        for d, c in enumerate(coeff):
            if c < 0:
                negative.append((lam, d, c))
            elif c > 0:
                positives += 1
                minpos = c if minpos is None else min(minpos, c)
    print("h =", h, "tested =", len(shapes), "zero =", len(zeros),
          "nonzero =", len(spans), "positive terms =", positives,
          "negative terms =", len(negative), "interior zeros =", gaps,
          "least positive =", minpos,
          "support envelope =", (min(s[0] for s in spans), max(s[1] for s in spans)) if spans else None)
    print("identically zero shapes:", zeros)
    if negative:
        lam, d, c = negative[0]
        print("NEGATIVE CERTIFICATE:", (h, lam, 3, d, c),
              "signed CT ascending =", list(reversed(raw(h, lam).all_coeffs())))
```
