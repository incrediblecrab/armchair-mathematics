```python
from functools import cache
from math import comb, factorial, prod

@cache
def Q(n, z):
    N = n + 1
    middle = N // 2 if n % 2 else 1
    return middle * prod(h * (N - h) + (N - 2*h)**2 * z
                         for h in range(1, n // 2 + 1))

@cache
def f(n, t):
    return prod(h + (n + 1 - h)*t for h in range(1, n + 1))

def hankel_det(values, r):
    A = [values[i:i+r] for i in range(r)]
    sign, prev = 1, 1
    for k in range(r - 1):
        p = next((i for i in range(k, r) if A[i][k]), None)
        if p is None:
            return 0
        if p != k:
            A[k], A[p] = A[p], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, r):
            v = A[i][k]
            for j in range(k + 1, r):
                A[i][j] = (pivot*A[i][j] - v*A[k][j]) // prev
        prev = pivot
    return sign * A[-1][-1]

def interpolate(values):
    # Consecutive nodes 0,1,...; Delta^k p(0)/k! multiplies x falling k.
    newton = []
    while values:
        q, rem = divmod(values[0], factorial(len(newton)))
        assert rem == 0
        newton.append(q)
        values = [b-a for a, b in zip(values, values[1:])]
    p = [newton[-1]]
    for k in reversed(range(len(newton) - 1)):
        p = [newton[k] - k*p[0]] + [
            p[j-1] - k*p[j] for j in range(1, len(p))
        ] + [p[-1]]
    return p

for r in (6, 10, 14):
    for d in (1, 3, 5, 9):
        D = r * (d + r - 1)
        m = D // 2
        ns = range(d, d + 2*r - 1)
        g = interpolate([hankel_det([Q(n, z) for n in ns], r)
                         for z in range(m + 1)])
        terms = [v * comb(D - 2*j, m - j) for j, v in enumerate(g)]
        central = sum(terms)

        # Independent extraction directly from (8.4), without factor pairing.
        direct = interpolate([hankel_det([f(n, t) for n in ns], r)
                              for t in range(D + 1)])
        assert direct[m] == central
        assert direct == direct[::-1]
        assert direct[0] == prod(factorial(i)*factorial(d+i) for i in range(r))
        positive = sum(v for v in terms if v > 0)
        negative = -sum(v for v in terms if v < 0)
        print(f"r={r} d={d} m={m} negative_g={sum(v < 0 for v in g)} "
              f"floor(10^6*negative_mass/positive_mass)={10**6*negative//positive} "
              f"central={central}", flush=True)
```
