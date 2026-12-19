```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import gcd, prod

N = 12

def eigenvalue_orbits():
    for d in range(1, N + 1):
        m = 2**d - (-1)**d
        seen = set()
        for a in range(m):
            if a in seen:
                continue
            orbit = []
            x = a
            while x not in seen:
                seen.add(x)
                orbit.append(x)
                x = -2*x % m
            assert x == a
            if len(orbit) == d:
                # Choose the primitive m-th root z with z^(m/3) = omega.
                t, rem = divmod(3 * sum(orbit), m)
                assert rem == 0
                yield d, t % 3

@cache
def partitions(k, cap):
    if k == 0:
        return ((),)
    return tuple((i,) + tail for i in range(1, min(k, cap) + 1)
                 for tail in partitions(k - i, i))

def centralizer(d, p):
    Q = 2**d
    mult = Counter(p)
    col_sq = sum(sum(i >= j for i in p)**2 for j in range(1, max(p) + 1))
    exp = col_sq - sum(m*(m+1)//2 for m in mult.values())
    return Q**exp * prod(Q**j - (-1)**(d*j)
                         for m in mult.values() for j in range(1, m + 1))

@cache
def choices(d, exclude_fixed_lines):
    terms = []
    for k in range(1, N//d + 1):
        ps = [p for p in partitions(k, k)
              if not (exclude_fixed_lines and d == 1 and 1 in p)]
        if ps:
            terms.append((k, sum(F(1, centralizer(d, p)) for p in ps), len(ps)))
    return terms

orbits = list(eigenvalue_orbits())

def class_sum(exclude_fixed_lines):
    # (dimension, determinant exponent) -> (full-unitary mass, class count)
    dp = {(0, 0): (F(1), 1)}
    for d, t in orbits:
        nxt = dp.copy()  # empty partition on this orbit
        for (n, e), (mass, count) in dp.items():
            for k, weight, number in choices(d, exclude_fixed_lines):
                if n + d*k > N:
                    break
                key = (n + d*k, (e + t*k) % 3)
                w, c = nxt.get(key, (0, 0))
                nxt[key] = (w + mass*weight, c + count*number)
        dp = nxt
    return dp

all_classes = class_sum(False)
deranging = class_sum(True)
for n in (6, 9, 12):
    assert all(all_classes[n, e][0] == F(1, 3) for e in range(3))
    mass, count = deranging[n, 0]
    delta = 3 * mass
    if n == 6:
        assert delta == F(1764737, 3870720), delta
    order = (2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(1, n+1))
             // (3*gcd(3, n)))
    D = order * delta
    assert D.denominator == 1
    degree = 2**(n-1) * (2**n - (-1)**n) // 3
    print(f"n={n} degree={degree} retained_U_classes={count} "
          f"delta={delta} (~{float(delta):.9f}) |PSU|={order} D={D} "
          f"325D-89|PSU|={325*D-89*order}")
```
