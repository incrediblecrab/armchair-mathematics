```python
from bisect import bisect_left
from fractions import Fraction
from itertools import permutations
from math import comb, factorial, isqrt

def W(n, j):
    assert 1 <= j <= n and n < 2*j + 2
    term = comb(n, j)**2 * factorial(n-j)
    total = term
    for i in range(n-j):
        a = j+i
        term, rem = divmod(term * (2*a+1) * (2*a) * (n-a),
                           (i+1) * (2*j+i) * (a+1)**2)
        assert rem == 0
        total += -term if i % 2 == 0 else term
    return total

def masses(n, k):
    if n > 8:
        return tuple(W(n, j) for j in (k-1, k, k+1))
    counts = [0] * (n+2)
    for w in permutations(range(n)):
        tails = []
        for x in w:
            i = bisect_left(tails, x)
            if i == len(tails):
                tails.append(x)
            else:
                tails[i] = x
        counts[len(tails)] += 1
    return counts[k-1:k+2]

def curvature_bounds(n, b2, ac):
    # C = 2 atanh(t). Bound t and the positive series remainder exactly.
    scale = 10**18
    q = scale * (b2-ac) // (b2+ac)
    lo, hi = Fraction(q, scale), Fraction(q+1, scale)
    assert 0 <= lo <= hi < 1
    def partial(t):
        return sum(t**i / i for i in (1, 3, 5, 7))
    unit = 10**9
    L = 2*n*unit*partial(lo)
    U = 2*n*unit*(partial(hi) + hi**9/(9*(1-hi**2)))
    return L.numerator // L.denominator, -(-U.numerator // U.denominator)

sizes = list(range(1, 513)) + [1024, 2048, 4096, 8192, 16384]
positive = equal = negative = 0
for m in sizes:
    k = 2*m - (isqrt(8*m*m)+1)//2
    a, b, c = masses(m, k)
    ac, b2 = a*c, b*b
    D = b2-ac
    positive += D > 0
    equal += D == 0
    negative += D < 0
    if D <= 0 or m in (8, 51):
        print("certificate (m,k,P_left,P_mid,P_right,D):", m, k, a, b, c, D)
    if m >= 128 and m & (m-1) == 0 and D > 0:
        L, U = curvature_bounds(m, b2, ac)
        print(f"m={m} k={k}: {L} <= 10^9*m*C <= {U}")
print("exact sign totals (positive, zero, negative):", positive, equal, negative)
```
