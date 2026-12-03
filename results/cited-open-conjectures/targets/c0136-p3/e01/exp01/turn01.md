```python
from fractions import Fraction as F
from math import comb, factorial

primes = (5, 7, 11, 13)
H = max(p * (p - 1) // 2 + 1 for p in primes)
S = {1: [F(1, 24**h * factorial(h)) for h in range(H + 1)]}

for n in range(2, max(primes) + 1):
    row = []
    for h in range(H + 1):
        split = F(0)
        for j in range(1, n // 2 + 1):
            k = n - j
            multiplicity = 1 if j == k else 2
            convolution = sum(S[j][b] * S[k][h - b] for b in range(h + 1))
            split += multiplicity * comb(n, j) * j**2 * k**2 * convolution
        lower = n**3 * row[h - 1] / 12 if h else F(0)
        row.append((lower + split / (2 * n)) / (2 * h + n - 1))
    assert row[0] == F(n)**(n - 3)
    assert 24 * row[1] == n**n - sum(
        factorial(k - 2) * comb(n, k) * n**(n - k) for k in range(2, n + 1)
    )
    S[n] = row

def strip(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v, x

print("p g d v_p(S) leading_unit_of_S r")
for p in primes:
    g, d = p * (p - 1) // 2 + 1, (3 * p - 1) // 2
    assert p * d == 3 * g - 3 + p
    s = S[p][g]
    a, u = strip(s.numerator, p)
    b, w = strip(s.denominator, p)
    scaled = p**(p + 1) * s
    assert scaled.denominator % p != 0
    r = scaled.numerator * pow(scaled.denominator, -1, p) % p
    print(p, g, d, a - b, u * pow(w, -1, p) % p, r)
```
