```python
from fractions import Fraction as F
from collections import Counter
from itertools import accumulate
from math import prod

N = 23
primes = [5, 7, 11, 13, 17, 19, 23]
target = F(89, 325)

def partitions(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

types = [[] for _ in range(N+1)]
for n in range(N+1):
    for p in partitions(n, n):
        mult = tuple(Counter(p).values())
        col_squares = sum((2*j+1)*k for j, k in enumerate(p))
        e = col_squares - sum(m*(m+1)//2 for m in mult)
        types[n].append((e, mult, 1 not in p))

def coefficients(q):
    factors = [1] + list(accumulate((q**i - (-1)**i for i in range(1, N+1)), int.__mul__))
    A, B = [], []
    for n, items in enumerate(types):
        total = restricted = F(0)
        for e, mult, allowed in items:
            w = F(1, q**e * prod(factors[m] for m in mult))
            total += w
            if allowed:
                restricted += w
        assert total == F(q**(n*(n-1)//2), factors[n])
        A.append(total)
        B.append(restricted)
    R = []
    for n in range(N+1):
        R.append(B[n] - sum(A[j]*R[n-j] for j in range(1,n+1)))
    # P = R^(q+1), via R P' = (q+1) R' P.
    P = [F(1)]
    for n in range(1, N+1):
        P.append(sum(((q+2)*j-n)*R[j]*P[n-j] for j in range(1,n+1))/n)
    return list(accumulate(P))

rows = []
for f in range(1, 13):
    q = 2**f
    delta = coefficients(q)
    if q == 2:
        assert delta[5] == F(5593, 12672)
    admissible = [d for d in primes if (q+1) % d]
    for d in admissible:
        x = delta[d]
        order = q**(d*(d-1)//2)*prod(q**i-(-1)**i for i in range(2,d+1))
        D = x*order
        assert D.denominator == 1 and 0 <= D <= order
        rows.append((x, d, q))
        if (d,q) in [(5,2), (7,2), (11,2), (7,4), (5,8)] or x <= target:
            print("d q delta D |G| 325D-89|G|:", d, q, x, D, order, 325*D-89*order)
    x,d = min((delta[d],d) for d in admissible)
    print("q, minimizing d, floor(10^6 * delta):", q, d, (10**6*x).__floor__())
x,d,q = min(rows)
print("tested, strict violations, equalities:", len(rows), sum(t[0]<target for t in rows), sum(t[0]==target for t in rows))
print("grid minimum (d,q), exact delta, exact excess:", (d,q), x, x-target)
```
