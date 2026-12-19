```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import factorial, prod

target = F(89, 325)

def cycle_types(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n + 1):
        for rest in cycle_types(n - k, k):
            yield (k,) + rest

@cache
def fixes_triple_partition(m):
    if m == 0:
        return {()}
    # On an orbit of r triples, the return map on one triple is in S_3.
    return {
        tuple(sorted(piece + rest))
        for r in range(1, m + 1)
        for piece in ((r, r, r), (r, 2*r), (3*r,))
        for rest in fixes_triple_partition(m - r)
    }

for n in (6, 9, 12):
    order = factorial(n) // 2
    counts = {}
    for typ in cycle_types(n):
        if (n - len(typ)) % 2 == 0:
            z = prod(k**a * factorial(a) for k, a in Counter(typ).items())
            counts[typ] = factorial(n) // z
    assert sum(counts.values()) == order
    fixed = fixes_triple_partition(n // 3)
    missed = {typ: size for typ, size in counts.items() if typ not in fixed}
    d = sum(missed.values())
    print(f"n={n}: {d}/{order} derangements; delta={F(d, order)}")
    if n <= 9:
        print("  Deranging cycle types and counts:", missed)
    else:
        for p in (7, 11):
            assert all(typ in missed for typ in counts if p in typ)
            mass = F(sum(s for typ, s in counts.items() if p in typ), order)
            print(f"  Proportion containing a {p}-cycle: {mass}")

# For n >= 15, after t <= 2 fixed letters and i <= 5 prescribed
# short cycles there are at least 15 - 2 - 2*5 >= 2 free letters.
# Thus exactly half of all completions have the required parity.
terms = [
    sum(F(1, factorial(i-b) * 2**b * factorial(b)) for b in range(i+1))
    for i in range(6)
]
avoid = sum((-1)**i * term for i, term in enumerate(terms))
bound = sum(avoid / factorial(t) for t in (1, 2))
print("Intersection sums:", ", ".join(map(str, terms)))
print("Avoidance lower bound:", avoid)
print("Triple-partition lower bound for every n=3m >= 15:", bound)
print("Margins above target: uniform =", bound - target,
      "; n=12 long cycles =", F(1, 7) + F(2, 11) - target,
      "; supplied k-subset bound =", F(1, 3) - target)
```
