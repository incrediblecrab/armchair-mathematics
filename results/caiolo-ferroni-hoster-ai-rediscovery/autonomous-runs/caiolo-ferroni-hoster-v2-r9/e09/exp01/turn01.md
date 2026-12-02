```python
from itertools import combinations, product
from functools import cache
from collections import Counter
from fractions import Fraction
from math import comb, prod

def addW(out, p, k, mult):
    mult *= (-1)**k
    for i, a in enumerate(p):
        for j in range(k + 1):
            out[i + j] += mult * a

def gamma(h):
    n = len(h) - 1
    rem = list(h)
    g = []
    for i in range(n // 2 + 1):
        a = rem[i]
        g.append(a)
        for j in range(n - 2*i + 1):
            rem[i+j] -= a * comb(n - 2*i, j)
    assert not any(rem)
    return tuple(g)

# A lower product interval has q Boolean factors of rank one and
# one full rank-two factor for each entry of L.
@cache
def subtypes(q, L):
    counts = Counter()
    for z in product(range(3), repeat=len(L)):
        full = tuple(m for m, v in zip(L, z) if v == 2)
        singles = z.count(1)
        weight = prod(m for m, v in zip(L, z) if v == 1)
        for j in range(q + 1):
            counts[j + singles, full] += comb(q, j) * weight
    return tuple(counts.items())

@cache
def J(q, L):
    n = q + 2*len(L)
    if n == 0:
        return (1,)
    out = [0]*(n + 1)
    for (a, B), w in subtypes(q, L):
        k = n - a - 2*len(B)
        if k:
            addW(out, J(a, B), k, -w)
    return tuple(out)

def product_H(L, r):
    out = [0]*r
    for (q, B), w in subtypes(0, L):
        k = r - 1 - q - 2*len(B)
        if k >= 0:
            addW(out, J(q, B), k, w)
    return tuple(out)

sizes = (2, 3, 4, 5)
r, d, b = 6, 3, 4
unions = list(combinations(range(b), d))
baseline = product_H(sizes, r)
corr = [product_H(tuple(sizes[i] for i in C), r) for C in unions]
print("baseline H, gamma:", baseline, gamma(baseline))
print("union, correction gamma:", list(zip(unions, map(gamma, corr))))

# Independent reconstruction: project each independent set of labels to
# its occupancy vector, then rank every subset of the expanded ground set.
blocks = tuple(((1 << m) - 1) << sum(sizes[:i]) for i, m in enumerate(sizes))
pairs = tuple(3 << (2*i) for i in range(b))
forbidden_masks = [sum(pairs[i] for i in C) for C in unions]
N = 1 << sum(sizes)
occupancy = [tuple((s & B).bit_count() for B in blocks) for s in range(N)]

def direct(chosen):
    forbidden = {forbidden_masks[j] for j in chosen}
    attainable = {tuple((s & B).bit_count() for B in pairs)
                  for s in range(1 << (2*b))
                  if s.bit_count() <= r and s not in forbidden}
    rk = bytearray(N)
    for s, occ in enumerate(occupancy):
        if occ in attainable:
            rk[s] = s.bit_count()
        else:
            t = s
            best = 0
            while t and best < r:
                bit = t & -t
                best = max(best, rk[s ^ bit])
                t ^= bit
            rk[s] = best
    flats = []
    for s in range(N):
        t = (N - 1) ^ s
        while t:
            bit = t & -t
            if rk[s | bit] == rk[s]:
                break
            t ^= bit
        else:
            flats.append(s)
    # Descending solve W H* = Z(-x), without J or subtraction.
    vals = {}
    for F in reversed(flats):
        k = r - rk[F]
        out = [0]*(k + 1)
        out[k] = (-1)**k
        for G, p in vals.items():
            if F & G == F:
                addW(out, p, rk[G] - rk[F], -1)
        if k:
            assert out.pop() == 0
        vals[F] = tuple(out)
    hist = tuple(sum(rk[F] == k for F in flats) for k in range(r + 1))
    return vals[0], hist

ratios = []
for mask in range(1 << len(unions)):
    chosen = tuple(j for j in range(len(unions)) if mask >> j & 1)
    h, hist = direct(chosen)
    predicted = tuple(a - sum(corr[j][i] for j in chosen)
                      for i, a in enumerate(baseline))
    assert h == predicted, (chosen, h, predicted)
    A, B, C = gamma(h)
    assert min(A, B, C) > 0
    ratios.append((Fraction(B*B, 4*A*C), chosen))
    if mask in (0, 3, 15):
        print("selected", [unions[j] for j in chosen],
              "flats by rank", hist, "H", h, "gamma", (A, B, C))
print("identities verified:", len(ratios),
      "minimum exact quadratic collision ratio and its selection:", min(ratios))
```
