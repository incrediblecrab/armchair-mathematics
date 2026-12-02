```python
from fractions import Fraction
from math import factorial, perm, prod

ms = (192, 384, 768)
rs = range(34, 41)
sizes = [m + t for m in ms for t in (-1, 0, 1)]
b = {s: [0] * 41 for s in sizes}
fall = {s: [perm(s, k) for k in range(41)] for s in sizes}

def partitions(n, cap):
    if n == 0:
        yield ()
    else:
        for a in range(min(n, cap), 0, -1):
            for rest in partitions(n - a, a):
                yield (a,) + rest

def hook_product(mu):
    below = [0] * (mu[0] if mu else 0)
    h = 1
    for width in reversed(mu):
        for c in range(width):
            h *= width - c + below[c]
            below[c] += 1
    return h

for j in range(41):
    square_sum = 0
    for mu in partitions(j, j):
        h = hook_product(mu)
        f, rem = divmod(factorial(j), h)
        assert rem == 0
        square_sum += f * f
        k = j - len(mu)
        offsets = tuple(j + a - i for i, a in enumerate(mu, 1))
        for s in sizes:
            # First-row factorization of the dimension of (s-j, mu).
            dim, rem = divmod(fall[s][k] * prod(s - u for u in offsets), h)
            assert rem == 0
            b[s][j] += dim * dim
    assert square_sum == factorial(j)

def convolution(s, t, r):
    return sum(b[s][j] * b[t][r-j] for j in range(r + 1))

results = {}
for m in ms:
    for r in rs:
        A = convolution(m - 1, m + 1, r)
        B = convolution(m, m, r)
        R = Fraction(m * m * (A - B), r * B)
        results[m, r] = R
        if A < B:
            print("COUNTEREXAMPLE m=n, r, d, A, B:", m, r, 2*m-r, A, B)

print("Positive normalized margins:", sum(q > 0 for q in results.values()), "/", len(results))
print("Rows: m; entries: floor(10^9 R) for r=34,...,40")
for m in ms:
    print(m, *(10**9 * results[m, r] // 1 for r in rs))
print("Exact reduced R = m^2(A-B)/(rB), by (m,r):")
for key, q in results.items():
    print(*key, q)
```
