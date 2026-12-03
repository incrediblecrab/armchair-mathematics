```python
from collections import Counter
from math import comb
from fractions import Fraction
import sympy as sp

x = sp.Symbol("x")
bounds = (10, 10, 10, 11, 12)
R = Fraction(167, 125)
assert R**12 > 32
assert tuple(int(8 + R**j + R**(-j)) for j in range(1, 6)) == bounds

def catalogue(a=(1,), sums=()):
    j = len(a)
    if j == 6:
        yield a + a[-2::-1]
        return
    t = sum(a[i] * sums[j-i-1] for i in range(1, j))
    B = bounds[j-1]
    for c in range(-((B+t)//j), (B-t)//j + 1):
        p = -j*c-t
        assert abs(p) <= B
        yield from catalogue(a+(c,), sums+(p,))

def graeffe(a):
    half = []
    for j in range(6):
        b = a[j]**2 + 2*sum((-1)**i * a[j-i]*a[j+i]
                              for i in range(1, j+1))
        half.append((-1)**j * b)
    return tuple(half + half[-2::-1])

binoms = [comb(10, j) for j in range(6)]

def measure_test(a, power, target):
    # For q=2^r, |a_j(G_q)|/binom(10,j) <= M^q <= ||G_q||_2.
    for r in range(13):
        q = 1 << r
        threshold = target**q
        for j, b in enumerate(binoms):
            if abs(a[j])**power >= b**power * threshold:
                return "ge", q, j
        if sum(v*v for v in a)**power < threshold**2:
            return "lt", q, None
        if r < 12:
            a = graeffe(a)
    return "unresolved", q, None

counts = Counter()
rejections = Counter()
survivors = []
for a in catalogue():
    counts["catalogue"] += 1
    tag, q, j = measure_test(a, 12, 32)
    if tag == "ge":
        rejections[q] += 1
        continue
    f = sp.Poly.from_list(a, gens=x, domain=sp.ZZ)
    if not f.is_irreducible:
        counts["reducible after Graeffe"] += 1
    elif f.is_cyclotomic:
        counts["cyclotomic irreducible after Graeffe"] += 1
    elif f.count_roots(-sp.oo, sp.oo):
        counts["irreducible with real root after Graeffe"] += 1
    else:
        survivors.append((a[:6], (tag, q), measure_test(a, 5, 2)))

print("catalogue accounting:", dict(counts))
print("certified M^12 >= 32, by first successful q:", sorted(rejections.items()))
print("survivors: first six descending coefficients (reflect to complete),",
      "M^12 vs 32, M^5 vs 2 (q and coefficient index):")
for row in survivors:
    print(row)
assert counts["catalogue"] == sum(rejections.values()) + len(survivors) + sum(
    v for k, v in counts.items() if k != "catalogue")
print("number of survivors:", len(survivors))

for D, k in [(16384, 6), (92160, 7)]:
    b = 2**(k-2)
    U = Fraction(4*((k+1)*D)**(b+2), 4**b)
    ceil_log2_U = (U.numerator-1).bit_length() - (U.denominator.bit_length()-1)
    assert U <= 2**ceil_log2_U and 50*ceil_log2_U < D
    assert (D+1)**(50*(b+2)) < 2*D**(50*(b+2))
    print("large-D interval start, k, ceil(log2 U), D-50*ceiling:",
          D, k, ceil_log2_U, D-50*ceil_log2_U)
s = sp.Symbol("s")
print("tail margin at s=101+t, ascending coefficients:",
      sp.Poly(((s+101)**3-50*(2*(s+101)**2+2*(s+101)+2)).expand(), s)
      .all_coeffs()[::-1])
```
