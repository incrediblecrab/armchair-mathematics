```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import prod

N = 12
targets = (6, 9, 12)

# An eigenvalue in an orbit of length d under x -> x^(-2) is an
# M-th root of unity. Keep only exact-length orbits to avoid repeats.
orbits = Counter()
for d in range(1, N + 1):
    M = 2**d - (-1)**d
    seen = set()
    for a in range(M):
        if a in seen:
            continue
        cycle = []
        x = a
        while x not in seen:
            cycle.append(x)
            seen.add(x)
            x = -2*x % M
        assert x == a
        if len(cycle) == d:
            s = sum(cycle) % M
            assert (3*s) % M == 0
            orbits[d, 3*s//M] += 1  # determinant exponent modulo 3

def partitions(k, least=1):
    if k == 0:
        yield ()
    for i in range(least, k + 1):
        for tail in partitions(k - i, i):
            yield (i,) + tail

@cache
def mass(d, k, forbid_one):
    total = Q(0)
    for p in partitions(k):
        if forbid_one and 1 in p:
            continue
        mult = Counter(p)
        squares = sum(min(a, b) for a in p for b in p)
        shift = sum(m*(m+1)//2 for m in mult.values())
        centralizer = 2**(d*(squares-shift)) * prod(
            2**(d*j) - (-1)**(d*j)
            for m in mult.values() for j in range(1, m+1)
        )
        total += Q(1, centralizer)
    return total

def tally(restricted):
    dp = {(0, 0): Q(1)}
    for (d, e), count in sorted(orbits.items()):
        terms = [(d*k, e*k, mass(d, k, restricted and d == 1))
                 for k in range(1, N//d + 1)]
        for _ in range(count):
            nxt = dp.copy()  # empty partition on this orbit
            for (n, det), v in dp.items():
                for dim, exponent, w in terms:
                    if n + dim > N:
                        break
                    if w:
                        key = (n + dim, (det + exponent) % 3)
                        nxt[key] = nxt.get(key, 0) + v*w
            dp = nxt
    return dp

full = tally(False)
assert all(full[n, e] == Q(1, 3) for n in range(1, N+1) for e in range(3))
restricted = tally(True)

print("n | degree | unrestricted det=1 | restricted det=1 | PSU delta | D | |PSU| | delta - 89/325")
for n in targets:
    degree = 2**(n-1) * (2**n - (-1)**n) // 3
    order_u = 2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(1, n+1))
    order_psu = order_u // 9  # determinant index 3, scalar center of SU of order 3
    c = restricted[n, 0]
    delta = 3*c
    D = delta * order_psu
    assert D.denominator == 1
    print(n, degree, full[n, 0], c, delta, D, order_psu, delta-Q(89, 325), sep=" | ")
```
