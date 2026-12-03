```python
from functools import cache
from math import comb, factorial, prod

@cache
def tails(i, cap):
    if i == 0:
        return ((),)
    return tuple((k,) + rest for k in range(min(i, cap), 0, -1)
                 for rest in tails(i - k, k))

@cache
def A(s, i):
    total = 0
    for tail in tails(i, s - i):
        rows = (s - i,) + tail
        hooks = prod(w - j + sum(v > j for v in rows[r + 1:])
                     for r, w in enumerate(rows) for j in range(w))
        f, rem = divmod(factorial(s), hooks)
        assert rem == 0
        total += f * f
    return total

def products(h, m, n):
    left = sum(A(m - 1, i) * A(n + 1, h - i) for i in range(h + 1))
    right = sum(A(m, i) * A(n, h - i) for i in range(h + 1))
    return left, right

def coefficient(h, m, n):
    left, right = products(h, m, n)
    return left - right

def root_tests(b):
    import sympy as sp
    t = sp.Symbol("t")
    p = sp.Poly(0, t, domain=sp.QQ)
    basis = sp.Poly(1, t, domain=sp.QQ)
    for j, v in enumerate(b):
        p += basis.mul_ground(v)
        basis = (basis * (t - j)).mul_ground(sp.Rational(1, j + 1))
    tests = {0}
    for (lo, hi), _ in p.intervals(eps=sp.Rational(1, 4)):
        if hi >= 0:
            # Includes integer roots and the nearest integers on either side.
            tests.update(range(max(0, int(sp.floor(lo)) - 1), int(sp.ceiling(hi)) + 2))
    return sorted(t for t in tests if p.eval(t) < 0)

rays = entries = strict = zeros = root_checks = 0
print("h | min (C(2h), m) | min (forward difference, m, order)")
for h in range(2, 13):
    base = 2 * h
    starts, differences = [], []
    for m in range(h + 1, base + 1):
        row = [coefficient(h, m, n) for n in range(base, 4 * h + 1)]
        b = []
        while row:
            b.append(row[0])
            row = [y - x for x, y in zip(row, row[1:])]
        assert b.pop() == 0
        assert b[-1] == factorial(2 * h) // factorial(h)
        starts.append((b[0], m))
        differences.extend((v, m, j) for j, v in enumerate(b))
        rays += 1
        entries += len(b)
        zeros += b.count(0)
        strict += min(b) > 0
        if h == 2:
            print("Newton coefficients:", (h, m), b)
        if min(b) < 0:
            root_checks += 1
            for t in root_tests(b):
                n = base + t
                left, right = products(h, m, n)
                assert left - right == sum(v * comb(t, j) for j, v in enumerate(b))
                assert left < right
                print("COUNTEREXAMPLE (m,n,d), left, right, signed coefficient:",
                      (m, n, m + n - h), left, right, left - right)
    print(h, min(starts), min(differences), sep=" | ")
print("rays, Newton entries, all-strict rays, zero entries, root-checked rays:",
      rays, entries, strict, zeros, root_checks)
```
