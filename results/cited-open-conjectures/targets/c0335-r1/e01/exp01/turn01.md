```python
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction
from math import comb

# Bit i selects the i-th depth-4 leaf from the left (i = 0,...,23).
# At each fork put the larger child code in the less significant bits.
orbits = {0: 1, 1: 1}
for width in (1, 2, 4):
    orbits = {
        (a << width) | b: orbits[a] * orbits[b] * (1 if a == b else 2)
        for a, b in combinations_with_replacement(sorted(orbits), 2)
    }
patterns = {}
for a, b, c in combinations_with_replacement(sorted(orbits), 3):
    permutations = 1 if a == c else 3 if a == b or b == c else 6
    patterns[(a << 16) | (b << 8) | c] = permutations * orbits[a] * orbits[b] * orbits[c]

coverage = Counter()
for mask, multiplicity in patterns.items():
    coverage[mask.bit_count()] += multiplicity
assert len(patterns) == 1771
assert all(coverage[k] == comb(24, k) and (1 << k) - 1 in patterns for k in range(25))

def parents(mask):
    p = [-1, 0, 0, 0] + [v for v in range(1, 22) for _ in range(2)]
    for i in range(24):
        if (mask >> i) & 1:
            p.extend((22 + i, 22 + i))
    return p

def distance_product(p, x):
    # Each edge contributes its descendant weight to (Dx)[root].
    # Crossing that edge changes the distance sum by total - 2*descendant.
    s = x.copy()
    for v in range(len(p) - 1, 0, -1):
        s[p[v]] += s[v]
    y = [sum(s[1:])] + [0] * (len(p) - 1)
    for v in range(1, len(p)):
        y[v] = y[p[v]] + s[0] - 2 * s[v]
    return y

M = 32
def certificate(mask, vectors=False):
    p = parents(mask)
    x = [1] * len(p)
    for _ in range(M):
        x = distance_product(p, x)
    y = distance_product(p, x)
    lo = hi = 0
    for i in range(1, len(p)):
        if y[i] * x[lo] < y[lo] * x[i]:
            lo = i
        if y[i] * x[hi] > y[hi] * x[i]:
            hi = i
    interval = Fraction(y[lo], x[lo]), Fraction(y[hi], x[hi])
    return (interval, x) if vectors else interval

bounds = {m: certificate(m) for m in patterns if 0 < m.bit_count() < 24}
S = 10**8
def floor_scaled(q):
    return S * q.numerator // q.denominator
def ceil_scaled(q):
    return -floor_scaled(-q)

wins, unresolved, margins = [], [], []
excluded = 0
print("m =", M, "scale =", S, "bit 0 = leftmost leaf")
print("k n alternatives  ceil(scale*U_C)  min_T floor(scale*L_T)")
for k in range(1, 24):
    c = (1 << k) - 1
    lc, uc = bounds[c]
    others = [m for m in bounds if m.bit_count() == k and m != c]
    print(k, 46 + 2*k, len(others), ceil_scaled(uc),
          min((floor_scaled(bounds[m][0]) for m in others), default="-"))
    for m in others:
        lt, ut = bounds[m]
        margins.append((lt - uc, ut - lc, k, m))
        if ut < lc:
            wins.append(m)
        elif uc < lt:
            excluded += 1
        else:
            unresolved.append(m)

print("strictly above complete:", excluded, "strictly below:", len(wins),
      "overlapping:", len(unresolved))
if wins:
    m = wins[0]
    c = (1 << m.bit_count()) - 1
    (lt, ut), x = certificate(m, True)
    (lc, uc), y = certificate(c, True)
    print("WIN: mask =", f"{m:06x}", "complete =", f"{c:06x}",
          "U_T =", ut, "< L_C =", lc, "x =", x, "y =", y)
if unresolved:
    print("overlapping masks:", [f"{m:06x}" for m in unresolved])
if margins:
    smallest_upper = min(b for a, b, k, m in margins)
    print("global minimum of rho(T)-rho(C) lies between scaled integers",
          floor_scaled(min(a for a, b, k, m in margins)), ceil_scaled(smallest_upper),
          "divided by", S)
    print("possible nearest alternatives (k, hex mask):",
          [(k, f"{m:06x}") for a, b, k, m in margins if a <= smallest_upper])
```
