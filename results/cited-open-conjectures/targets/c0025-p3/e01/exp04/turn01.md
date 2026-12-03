```python
from fractions import Fraction as F
from math import factorial, gcd, prod
from sympy.utilities.iterables import partitions

target = F(89, 325)

def lengths(m):
    return ([j for j in range(3*m//2 + 1, 2*m + 1) if gcd(j, 6) == 1],
            [j for j in range(2*m + 1, 3*m - 1) if j % 3])

def sieve(m):
    a, b = lengths(m)
    return sum((F(1, j) for j in a + b), F(0)) + (F(2, 3*m - 1) if m % 2 == 0 else 0)

bounds = {m: sieve(m) for m in range(3, 54)}
passed = [m for m, s in bounds.items() if s >= target]
survivors = [m for m in bounds if m not in passed]
print("Sieved out:", len(passed), "of", len(bounds))
print("Smallest successful full sieve sum:", min((bounds[m], m) for m in passed))
print("Survivors (m, sieve sum):", [(m, str(bounds[m])) for m in survivors])

# Under m -> m+12 the two interval counts increase by 2 and 8.
# Thus this correction to m times the coarse lower bound is periodic.
def correction(m):
    a, b = lengths(m)
    return F(len(a), 2) + F(len(b), 3) - F(11*m, 36)

c = min(correction(m) for m in range(2, 14))
assert -F(5, 3) <= c <= 0
print("Minimum tail correction:", c)
print("Certified lower bound for m >= 54:", F(11, 36) + c/54)

def fixes_partition(parts, m):
    if all(j % 3 == 0 for j in parts):
        return True

    # For a block transposition, every odd cycle must lie in the fixed block.
    need = m - sum(j for j in parts if j % 2)
    if need >= 0:
        sums = 1
        for j in parts:
            if j % 2 == 0:
                sums |= sums << j
        if sums & (1 << need):
            return True

    # For the identity on blocks, record the loads of the first two blocks.
    if max(parts) > m:
        return False
    states = {(0, 0)}
    used = 0
    for j in parts:
        new = set()
        for a, b in states:
            if a + j <= m:
                new.add((a + j, b))
            if b + j <= m:
                new.add((a, b + j))
            if used - a - b + j <= m:
                new.add((a, b))
        states = new
        used += j
    return (m, m) in states

for m in [2] + survivors:
    n = 3*m
    fact = factorial(n)
    total = D = even_types = deranging_types = 0
    for mult in partitions(n):
        if (n - sum(mult.values())) % 2:
            continue
        parts = [j for j, k in mult.items() for _ in range(k)]
        z = prod(j**k * factorial(k) for j, k in mult.items())
        size = fact // z
        total += size
        even_types += 1
        if not fixes_partition(parts, m):
            D += size
            deranging_types += 1
    assert 2*total == fact
    print(f"m={m}: deranging/even cycle types={deranging_types}/{even_types}, "
          f"D={D}, |A_{n}|={total}, delta={F(D, total)}, "
          f"650D-89({n}!)={650*D-89*fact}, counterexample={650*D < 89*fact}")
```
