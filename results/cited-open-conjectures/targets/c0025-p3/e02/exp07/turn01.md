```python
from fractions import Fraction
from itertools import combinations
from math import factorial, prod
import sympy as s
from sympy.utilities.iterables import partitions

m = 3
n = 2*m
letters = frozenset(range(n))
sides = [frozenset(c) for c in combinations(letters, m) if 0 in c]
total = derangements = 0

print("cycle lengths | elements | fixed unordered partitions")
for a in partitions(n):
    lengths = sorted(j for j, count in a.items() for _ in range(count))
    if (n - len(lengths)) % 2:
        continue
    size = factorial(n) // prod(j**count * factorial(count) for j, count in a.items())
    total += size

    coeff = [1] + [0]*m
    image = []
    for j in lengths:
        for i in range(m, j-1, -1):
            coeff[i] += coeff[i-j]
        start = len(image)
        image.extend([*range(start+1, start+j), start])

    fixed = sum(frozenset(image[i] for i in b) in (b, letters-b) for b in sides)
    deranges = coeff[m] == 0 and any(j % 2 for j in lengths)
    assert deranges == (fixed == 0)
    if deranges:
        derangements += size
    print(tuple(lengths), size, fixed)

assert total == factorial(n)//2
print("degree, D, |G|, delta:", len(sides), derangements, total,
      Fraction(derangements, total))

# Odd j > m are disjoint cycle events. Their masses in A_(2m) are 1/j,
# plus another 1/j at j=2m-1, where the lone remaining letter is fixed.
k = s.symbols("k", integer=True, positive=True)
for parity in (0, 1):
    M = 2*k + parity
    first, last = M + 1 + parity, 2*M - 1
    count = s.simplify((last-first)/2 + 1)
    mean = (first+last)/2
    reciprocal_bound = s.factor(count/mean)
    bound = reciprocal_bound + 1/last
    print("m =", M, "| odd lengths:", count, "| sum(1/j) >=",
          reciprocal_bound, "| bound minus 1/3 =", s.factor(bound - s.Rational(1, 3)))

M = s.symbols("m", positive=True)
uniform = (M-1)/(3*M+1) + 1/(2*M-1)
print("uniform bound minus 1/3:", s.factor(uniform - s.Rational(1, 3)))
print("1/3 minus target:", Fraction(1, 3) - Fraction(89, 325))
```
