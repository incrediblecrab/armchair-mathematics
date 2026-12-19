```python
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate
from math import prod

N = 31
primes = (5, 7, 11, 13, 17, 19, 23, 29, 31)
bound = F(89, 325)

def partitions(n, largest):
    if n == 0:
        yield ()
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

P = [F(1)]
for j in range(1, N + 1):
    P.append(P[-1] * (1 - F(1, (-2)**j)))

A, B = [F(0)] * (N + 1), [F(0)] * (N + 1)
for n in range(N + 1):
    for lam in partitions(n, n):
        # For decreasing parts, this is the sum of squared column lengths.
        exponent = sum((2*i + 1)*k for i, k in enumerate(lam))
        w = F(1, 2**exponent) / prod(P[m] for m in Counter(lam).values())
        A[n] += w
        if 1 not in lam:
            B[n] += w
    assert A[n] == F(1, 2**n) / P[n]

R = []
for k in range(N + 1):
    R.append(B[k] - sum(A[i]*R[k-i] for i in range(1, k + 1)))

def mul(a, b):
    return [sum(a[i]*b[k-i] for i in range(k + 1)) for k in range(N + 1)]

delta = list(accumulate(mul(mul(R, R), R)))
assert delta[5] == F(5593, 12672)
for n in primes:
    d = delta[n]
    order = 2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(2, n+1))
    count = d * order
    assert count.denominator == 1
    if n <= 11 or d < bound:
        print(f"n={n}: delta={d}, derangements={count}, group_order={order}")
    print(f"n={n}: delta={float(d):.12f}, exact delta > 2/5: {d > F(2,5)}")

# At t=3/2, B(t) <= A(t) <= 4 since P[j] >= 1.
# A(x)^(-1) = product_{i>=0}(1-(-1/2)^i*x/2), whose absolute
# coefficient sum at t is <= exp(t) < 5. Thus the sum of absolute
# coefficients of (B/A)^3 beyond degree N is <= (4*5)^3/t^(N+1).
tail = 8000 * F(2, 3)**(N+1)
print("tail bound:", tail, "< 1/50:", tail < F(1, 50))
print("exact delta[31] > 21/50:", delta[N] > F(21, 50))
print("uniform lower bound delta[31] - tail > 2/5:", delta[N] - tail > F(2, 5))
```
