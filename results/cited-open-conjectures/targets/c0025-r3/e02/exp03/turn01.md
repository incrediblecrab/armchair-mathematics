```python
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, prod

def cycle_types(n, cap=None):
    if n == 0:
        yield ()
        return
    for k in range(min(n, cap if cap is not None else n), 0, -1):
        for rest in cycle_types(n - k, k):
            yield (k,) + rest

def fixes_partition(t, b):
    if all(k % 3 == 0 for k in t):
        return True

    # A block transposition forces all odd cycles into its fixed block.
    target = b - sum(k for k in t if k % 2)
    if target >= 0:
        sums = 1
        for k in t:
            if k % 2 == 0:
                sums |= sums << k
        if (sums >> target) & 1:
            return True

    if t[0] > b:
        return False
    # Bit j of rows[i]: two disjoint collections have sums i and j.
    # All unselected cycles go into the third block.
    rows = [1] + [0] * b
    mask = (1 << (b + 1)) - 1
    for k in t:
        rows = [(v | (v << k) | (rows[i-k] if i >= k else 0)) & mask
                for i, v in enumerate(rows)]
    return bool((rows[b] >> b) & 1)

def stabilizer_types(b):
    # Independent check: construct every type in one partition stabilizer.
    p = list(cycle_types(b))
    types = {tuple(sorted(a + c + d, reverse=True))
             for a, c, d in combinations_with_replacement(p, 3)}
    types.update(tuple(sorted(a + tuple(2*k for k in c), reverse=True))
                 for a in p for c in p)
    types.update(tuple(3*k for k in a) for a in p)
    return types

threshold = Fraction(89, 325)
best = None
print("b | even types | deranging types | exact delta | decimal")
for b in range(3, 13):
    n = 3*b
    fac = factorial(n)
    order = fac // 2
    stabilizer = stabilizer_types(b)
    total = derangements = even_types = 0
    rejected = []
    for t in cycle_types(n):
        if (n - len(t)) % 2:
            continue
        even_types += 1
        z = prod(k**m * factorial(m) for k, m in Counter(t).items())
        size, remainder = divmod(fac, z)
        assert remainder == 0
        total += size
        fixed = fixes_partition(t, b)
        assert fixed == (t in stabilizer), (b, t)
        if not fixed:
            rejected.append((t, z, size))
            derangements += size
    assert total == order
    delta = Fraction(derangements, order)
    print(b, even_types, len(rejected), delta, f"{float(delta):.8f}", sep=" | ")
    if best is None or delta < best[0]:
        best = delta, b, derangements, order, rejected

delta, b, derangements, order, rejected = best
print("minimum: b =", b, "degree =", factorial(3*b)//(6*factorial(b)**3))
print("derangements =", derangements, "group order =", order)
print("minimum minus 89/325 =", delta - threshold)
print("minimizer certificate: cycle type | z_lambda | element count")
for t, z, size in rejected:
    print(t, z, size, sep=" | ")
```
