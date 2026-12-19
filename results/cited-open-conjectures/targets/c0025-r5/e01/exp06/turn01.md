```python
from collections import Counter
from fractions import Fraction as Q
from math import factorial, gcd, prod

target = Q(89, 325)

def sieve(m):
    lengths = [L for L in range(3*m//2 + 1, 2*m + 1) if gcd(L, 6) == 1]
    lengths += [L for L in range(2*m + 1, 3*m - 1) if L % 3]
    return sum((Q(1, L) for L in lengths), Q(0))

bounds = {m: sieve(m) for m in range(3, 72) if m != 5}
passed = [m for m, b in bounds.items() if b >= target]
unresolved = sorted(bounds.keys() - set(passed))
weakest = min(passed, key=bounds.get)
print("Finite sieve: passed", len(passed), "unresolved", unresolved)
print("Weakest passing sieve: m =", weakest, "mass =", bounds[weakest])

def partitions(n, cap):
    if n == 0:
        yield ()
    else:
        for j in range(min(n, cap), 0, -1):
            for tail in partitions(n-j, j):
                yield (j,) + tail

def fixes_partition(parts, m):
    if all(j % 3 == 0 for j in parts):
        return True

    need = m - sum(j for j in parts if j % 2)
    if need >= 0:
        sums = 1
        for j in parts:
            if j % 2 == 0:
                sums |= sums << j
        if (sums >> need) & 1:
            return True

    if parts[0] > m:
        return False
    # Track loads in two blocks; at (m,m) the third automatically has load m.
    loads = {(0, 0)}
    for j in parts:
        loads = (loads | {(a+j, b) for a, b in loads if a+j <= m}
                       | {(a, b+j) for a, b in loads if b+j <= m})
    return (m, m) in loads

for m in unresolved:
    n = 3*m
    fact = factorial(n)
    total = der = 0
    der_types = []
    for parts in partitions(n, n):
        if (n - len(parts)) % 2:
            continue
        z = prod(j**a * factorial(a) for j, a in Counter(parts).items())
        size = fact // z
        total += size
        if not fixes_partition(parts, m):
            der += size
            der_types.append((parts, size))
    assert total == fact//2 and Q(der, total) >= bounds[m]
    print("m =", m, "sieve =", bounds[m], "degree =", fact//(6*factorial(m)**3))
    print("Derangements =", der, "group order =", total,
          "delta =", Q(der, total), "delta - target =", Q(der, total) - target)
    if len(der_types) <= 40:
        print("Deranging cycle types and element counts:", der_types)

print("Supplied m=5 certificate:", Q(1,11) + Q(1,13) + Q(8,81) + Q(1,48))
# Replacing the two floors by (m-11)/12 and (m-4)/3 gives
# 11/36 - 65/(36*m), increasing for m >= 72.
print("Uniform lower bound for m >= 72:", Q(11,36) - Q(65,36*72))
```
