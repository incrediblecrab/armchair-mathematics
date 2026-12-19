```python
from fractions import Fraction as F
from math import comb, factorial

cases = [(7, 22, 10), (11, 56, 16), (13, 79, 19)]
G = max(g for p, g, d in cases)
N = max(p for p, g, d in cases)
A = [[F(0) for g in range(G + 1)] for n in range(N + 1)]

for n in range(1, N + 1):
    for g in range(G + 1):
        if (g, n) == (0, 1):
            A[n][g] = F(1)
            continue
        rhs = F(n**3, 12) * A[n][g-1] if g else F(0)
        for j in range(1, n // 2 + 1):
            k = n - j
            multiplicity = 1 if j == k else 2
            weight = F(multiplicity * comb(n, j) * j*j * k*k, 2*n)
            rhs += weight * sum(A[j][h] * A[k][g-h] for h in range(g + 1))
        A[n][g] = rhs / (2*g + n - 1)
    assert A[n][0] == F(n)**(n-3)

assert all(A[1][g] == F(1, 24**g * factorial(g)) for g in range(G + 1))
assert A[2][1] == F(1, 8)

def vp(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v

for p, g, d in cases:
    assert p*d == 3*g - 3 + p
    a = A[p][g]
    v = vp(a.numerator, p) - vp(a.denominator, p)
    b = p**(p+1) * a
    num, den = b.numerator % p, b.denominator % p
    assert den != 0
    residue = num * pow(den, -1, p) % p
    print(f"(p,g,d)={(p,g,d)}: v_p(A)={v}, "
          f"scaled (num,den) mod p=({num},{den}), diagonal residue={residue}")
    if residue:
        print(f"Exact auxiliary certificate A({g},{p}) = {a}")
```
