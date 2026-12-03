```python
from math import comb
from fractions import Fraction

def shifted_diagram(parts):
    return {(i, j) for i, length in enumerate(parts, 1)
            for j in range(i, i + length)}

def direct_counts(n, mu):
    lam = tuple(range(n, 2, -1)) + (1,)
    cells = sorted(shifted_diagram(lam) - shifted_diagram((mu,)))
    m = len(cells)
    pred = [sum(1 << k for k, (a, b) in enumerate(cells)
                if (a == i and b < j) or (b == j and a < i))
            for i, j in cells]
    ideals = [I for I in range(1 << m)
              if all(not (I >> k & 1) or (I & p) == p
                     for k, p in enumerate(pred))]
    subsets = [[k for k, J in enumerate(ideals) if (J & I) == J]
               for I in ideals]
    ways = [int(I == 0) for I in ideals]
    for t in range(m + 1):
        yield ways[-1]
        ways = [sum(ways[k] for k in ks) for ks in subsets]

# shifted[s] stores the numerator of F_n(t-s), in ascending degree.
shifted = [[1] for _ in range(5)]
den = 1
totals = {r: [0, 0, 0] for r in (3, 4)}  # negative, zero, positive
for n in range(1, 33):
    for i in range(1, n + 1):
        a = i + n - 2
        den *= a + 1
        for s, p in enumerate(shifted):
            shifted[s] = [(a - s)*x + y for x, y in zip(p + [0], [0] + p)]
    if n < 3:
        continue
    d = n*(n + 1)//2
    for r in (range(5) if n == 4 else (3, 4)):
        w = [(-1)**s * comb(r, s) for s in range(r + 1)]
        c = [sum(u*v for u, v in zip(w, col)) for col in zip(*shifted[:r+1])]
        assert not any(c[d-r+1:])
        c = c[:d-r+1]
        assert c[-1] > 0 and sum(c) == den
        if n == 4:
            print("N=4 base: r, denominator, ascending numerators:", r, den, c)
        if r < 3:
            continue
        if n <= 5:
            for t, count in enumerate(direct_counts(n, r-2)):
                assert sum(v*t**k for k, v in enumerate(c)) == den*count
        if n == 3:
            print("N=3 control: r, ascending coefficients:", r,
                  [str(Fraction(v, den)) for v in c])
            continue
        signs = [sum(v < 0 for v in c), c.count(0), sum(v > 0 for v in c)]
        totals[r] = [x+y for x, y in zip(totals[r], signs)]
        if signs[0]:
            k = next(k for k, v in enumerate(c) if v < 0)
            print("NEGATIVE: N, mu, degree, coefficient:", n, r-2, k, Fraction(c[k], den))
        if n == 32:
            print("N=32: r, degree, linear coefficient:", r, d-r, Fraction(c[1], den))
print("N=4..32 totals by r (negative, zero, positive):", totals)
print("Direct shifted-cell counts matched at degree+1 points for N=3,4,5 and both trims.")
```
