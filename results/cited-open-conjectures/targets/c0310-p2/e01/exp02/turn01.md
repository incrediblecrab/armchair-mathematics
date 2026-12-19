```python
from fractions import Fraction
from math import factorial, prod

K = 8
R = 40
shifts = (0, 1, 4, 12)
N = max(shifts) + 2 * (R - 1)
one = (1,) + (0,) * K
fac = [factorial(n) for n in range(N + 2)]
harm = [Fraction(0)]
for n in range(1, N + 2):
    harm.append(harm[-1] + Fraction(1, n))

def moment(n):
    p = list(one)
    for h in range(1, n + 1):
        b = n + 1 - h
        for k in range(min(h, K), 0, -1):
            p[k] = b * p[k] + h * p[k - 1]
        p[0] *= b
    return tuple(p)

def condense(left, middle, right, divisor):
    q = []
    for k in range(K + 1):
        num = sum(left[j] * right[k-j] - middle[j] * middle[k-j]
                  for j in range(k + 1))
        num -= sum(divisor[j] * q[k-j] for j in range(1, k + 1))
        value, remainder = divmod(num, divisor[0])
        assert remainder == 0
        q.append(value)
    return tuple(q)

def check_edges(p, r, s):
    assert p[0] == prod(fac[j] * fac[s+j] for j in range(r)), (r, s, 0)
    linear = r * (r+s) * (harm[r+s] - 1) + r * (r-1) // 2
    assert p[1] * linear.denominator == p[0] * linear.numerator, (r, s, 1)

older = [one] * (N + 1)
old = [moment(n) for n in range(N + 1)]
for s, p in enumerate(old):
    check_edges(p, 1, s)

grid = {}
for r in range(2, R + 1):
    new = []
    for s in range(len(old) - 2):
        p = condense(old[s], old[s+1], old[s+2], older[s+2])
        check_edges(p, r, s)
        new.append(p)
        if r >= 12 and s in shifts:
            grid[r, s] = p
    older, old = old, new

assert len(grid) == 116
print("minors:", len(grid), "mixed coefficients:", len(grid) * K)
for k in range(1, K + 1):
    vals = [p[k] for p in grid.values()]
    print("k, negative, zero, positive:", k, sum(x < 0 for x in vals),
          vals.count(0), sum(x > 0 for x in vals))

bad = next(((r, s, k, p[k]) for (r, s), p in grid.items()
            for k in range(1, K + 1) if p[k] < 0), None)
if bad is not None:
    r, s, k, coeff = bad
    print("NEGATIVE: rows", list(range(r)), "columns", list(range(s, s+r)),
          "a exponent", k, "b exponent", r * (s+r-1) - k, "coefficient", coeff)
else:
    ratio, r, s, k = min((Fraction(p[k], p[k-1]), r, s, k)
                         for (r, s), p in grid.items() for k in range(1, K + 1)
                         if p[k-1] > 0)
    print("minimum successive coefficient ratio c[k]/c[k-1]:", ratio,
          "at (r,s,k) =", (r, s, k))
    p = grid[12, 0]
    print("(12,0), c[1]/c[0] =", Fraction(p[1], p[0]),
          "c[8]/c[0] =", Fraction(p[8], p[0]))
print("All factorial constant and harmonic linear checks passed.")
```
