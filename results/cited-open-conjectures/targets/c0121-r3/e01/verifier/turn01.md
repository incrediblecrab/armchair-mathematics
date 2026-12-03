```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd

bad = ((0,2), (2,4), (0,4), (5,7), (7,9), (5,9), (0,5))
good = ((1,3), (1,6), (1,7), (1,8), (1,9), (3,5), (3,6))
fixed = (-10, 6, -7, 2, -19, 6)
zero = (0,) * 7

def crosses(s, t):
    i, j = s
    k, l = t
    return i < k < j < l or k < i < l < j

def multiply(P, Q):
    R = Counter()
    for u, c in P.items():
        for v, d in Q.items():
            R[tuple(x+y for x, y in zip(u, v))] += c*d
    return R

def chart(T):
    assert len(set(T)) == 10-3
    assert all(0 <= i < j <= 9 and 1 < j-i < 9 for i, j in T)
    assert not any(crosses(s, t) for s, t in combinations(T, 2))
    basis = {s: tuple(int(k == j) for k in range(7)) for j, s in enumerate(T)}

    @cache
    def p(i, j):
        if j-i in (1, 9):
            return Counter({zero: 1})
        if (i, j) in basis:
            return Counter({basis[i, j]: 1})
        t = next(t for t in T if crosses((i, j), t))
        a, b, c, d = sorted((i, j) + t)
        numerator = multiply(p(a, b), p(c, d)) + multiply(p(a, d), p(b, c))
        return Counter({tuple(x-y for x, y in zip(u, basis[t])): n
                        for u, n in numerator.items()})
    return p

g = chart(good)
G = g(3, 6)
for _ in range(19):
    G = multiply(G, g(1, 8))
print("good chart: (exponents, coefficient)", list(G.items()))

p = chart(bad)
A, B = p(1, 8), p(3, 6)
lo, hi = tuple(map(min, zip(*A))), tuple(map(max, zip(*A)))
print("coordinate minima for p18 and p36:", lo, tuple(map(min, zip(*B))))

# After each multiplication only discard a term if the remaining factors
# cannot reach a prescribed exponent. Never constrain the h exponent.
D = B
for remaining in reversed(range(19)):
    low = tuple(t-remaining*y for t, y in zip(fixed, hi))
    high = tuple(t-remaining*x for t, x in zip(fixed, lo))
    D = Counter({u: n for u, n in multiply(D, A).items()
                 if all(l <= x <= r for x, l, r in zip(u, low, high))})

assert all(u[:6] == fixed for u in D)
slice_h = dict(sorted((u[6], n) for u, n in D.items()))
print("bad chart: h exponent -> exact coefficient", slice_h)
scale = gcd(*slice_h.values())
print("common factor:", scale)
print("primitive slice:", {q: n//scale for q, n in slice_h.items()})
```
