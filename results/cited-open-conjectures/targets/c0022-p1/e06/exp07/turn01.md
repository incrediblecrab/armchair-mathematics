```python
from fractions import Fraction
from math import gcd
from collections import Counter

# G[m][r] counts r-spaces in F_2^m, by splitting on a hyperplane.
L = 128
G = [[1]]
for m in range(1, L + 1):
    row = G[-1]
    G.append([1] + [row[r] + (row[r-1] << (m-r))
                      for r in range(1, m)] + [1])

def first_shells(m, r, M):
    N = 1 << m
    k = (N-1)**2
    theta = (1 << (2*m-r)) - 2*N + 1
    a1, b1 = 2*(N-2), (N-2)**2
    u1 = Fraction(theta, k)
    u2 = (theta*u1 - 1 - a1*u1) / b1
    return theta, M*u1, M*u2

def sign_sum(x, M):
    return x.denominator == 1 and abs(x) <= M and (M-x.numerator) % 2 == 0

unrestricted = Counter()
survivors = []
for m in range(6, L+1):
    for s in range(1, m-4):  # m-s >= 5
        r = s+1
        M = ((1 << m)-1)*G[m][r]
        t, x, y = first_shells(m, r, M)
        assert M-x == (1 << (2*m-r))*G[m-1][r-1]
        unrestricted['tested'] += 1
        unrestricted['pass_shell_1'] += sign_sum(x, M)
        unrestricted['nonintegral_shell_2'] += (y.denominator != 1)
        if sign_sum(x, M) and sign_sum(y, M):
            survivors.append((m,s))
        if (m,s) in {(7,1),(7,2),(8,2),(8,3),(9,4),(10,5)}:
            print("C_s", (m,s), "M =", M, "theta =", t,
                  "M*u1 =", x, "M*u2 =", y)

restricted = Counter()
for m in range(6, L+1):
    for h in range(1, m):  # h = dim_F2 H, nonzero proper H
        M = G[m][2]*((1 << (m-h))-1)
        t, x, _ = first_shells(m, 2, M)
        D = ((1 << m)-1)//((1 << gcd(m,h))-1)
        assert x.denominator == D
        restricted['dimension_pairs'] += 1
        restricted['nonintegral_shell_1'] += (D != 1)
        if (m,h) in {(7,6),(8,4)}:
            print("C_H", (m,h), "M =", M, "theta =", t, "M*u1 =", x)

print("unrestricted", dict(unrestricted), "survivors", survivors)
print("restricted", dict(restricted))
```
