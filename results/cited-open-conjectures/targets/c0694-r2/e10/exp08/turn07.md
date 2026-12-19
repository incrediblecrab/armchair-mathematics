```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb, factorial, prod

# Independent spectral check on the same n=25 block-word equations.
alpha = (9, 4, 4, 4, 4)
n = sum(alpha)
degree = comb(n, 2)
P = prod(factorial(a) for a in alpha)
words = factorial(n) // P

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(min(n, cap), 0, -1)
                 for p in parts(n-a, a))

@cache
def dim(p):
    hooks = [r-j + sum(s > j for s in p[i+1:])
             for i, r in enumerate(p) for j in range(r)]
    q, rem = divmod(factorial(sum(p)), prod(hooks))
    assert rem == 0
    return q

# Young's rule: count tableaux by removing the last horizontal strip.
@cache
def kostka(p, k):
    if k == 0:
        return int(not p)
    total = sum(alpha[:k-1])
    out = 0
    for q in parts(total, p[0] if p else 0):
        if len(q) > len(p):
            continue
        r = q + (0,) * (len(p)-len(q))
        if all(a >= b >= c for a, b, c in zip(p, r, p[1:] + (0,))):
            out += kostka(q, k-1)
    return out

# Murnaghan-Nakayama at (2,1^23): remove one rim domino,
# then evaluate the remaining character at the identity.
def chi_transposition(p):
    val = 0
    a = p + (0, 0)
    for i, x in enumerate(p):
        if x-2 >= a[i+1]:
            q = list(p)
            q[i] -= 2
            val += dim(tuple(y for y in q if y))
        if x == a[i+1] and x > a[i+2]:
            q = list(p)
            q[i] -= 1
            q[i+1] -= 1
            val -= dim(tuple(y for y in q if y))
    return val

spec = Counter()
shapes = Counter()
for p in parts(n, n):
    if len(p) > len(alpha):
        continue
    mult = kostka(p, len(alpha))
    if not mult:
        continue
    eig, rem = divmod(degree * chi_transposition(p), dim(p))
    assert rem == 0
    spec[eig] += mult * dim(p)
    shapes[eig] += 1

diagonal = sum(comb(a, 2) for a in alpha)
assert sum(spec.values()) == words
assert sum(s*m for s,m in spec.items()) == words * diagonal
assert sum(s*s*m for s,m in spec.items()) == words * (diagonal**2 + degree-diagonal)
assert spec[degree] == 1
forced = Fraction(P//2, degree)
print("constituent shapes", sum(shapes.values()), "distinct eigenvalues", len(spec))
print("lowest eigenvalue", min(spec), "multiplicity", spec[min(spec)],
      "nullity", spec.get(0, 0), "total dimension", sum(spec.values()))
print("odd targets per word", P//2, "forced centers", forced,
      "integral", forced.denominator == 1)
```
