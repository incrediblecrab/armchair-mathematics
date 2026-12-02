```python
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial, prod
from sympy.utilities.iterables import partitions

n, k = 7, 2
target = Fraction(89, 325)
even_total = 0
deranging_types = {}

for mult in partitions(n):
    if (n - sum(mult.values())) % 2:
        continue
    size = factorial(n) // prod(j**m * factorial(m) for j, m in mult.items())
    even_total += size
    bits = 1
    for j, m in mult.items():
        for _ in range(m):
            bits |= bits << j
    if not (bits & (1 << k)):
        cycle_type = tuple(sorted((j for j, m in mult.items() for _ in range(m)), reverse=True))
        deranging_types[cycle_type] = size

# Independent count: test the action on each unordered pair directly.
pairs = list(combinations(range(n), k))
direct = 0
for p in permutations(range(n)):
    if sum(p[a] > p[b] for a, b in pairs) % 2:
        continue
    if all(tuple(sorted((p[a], p[b]))) != (a, b) for a, b in pairs):
        direct += 1

assert even_total == factorial(n) // 2
assert direct == sum(deranging_types.values())
delta = Fraction(direct, even_total)
print("degree:", len(pairs), "group order:", even_total)
print("deranging cycle types and counts:", deranging_types)
print("direct count:", direct, "delta:", delta, "margin over target:", delta - target)
print("k=1 bound:", 1 - 1 + Fraction(1, 2) - Fraction(1, 6))
print("uniform k>=2 bound:", Fraction(8, 25), "margin:", Fraction(8, 25) - target)
```
