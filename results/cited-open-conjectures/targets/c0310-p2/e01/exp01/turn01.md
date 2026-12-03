```python
from fractions import Fraction
from math import factorial

def f(j):
    p = [1]
    for h in range(1, j + 1):
        c = j + 1 - h
        p = [c*x + h*y for x, y in zip(p + [0], [0] + p)]
    assert p == p[::-1] and p[0] == factorial(j) and sum(p) == (j + 1)**j
    return p

def product_coeff(p, q, k):
    return sum(p[i] * q[k-i]
               for i in range(max(0, k-len(q)+1), min(k, len(p)-1)+1))

F = [f(j) for j in range(146)]
smallest = witness = None
for gap in (1, 2, 4, 8, 16):
    neg = zero = pos = covered = 0
    best = None
    for m in range(12, 129):
        n = m + gap
        D = m + n + 1
        covered += D + 1
        mass = 0
        for k in range(D//2 + 1):
            A = product_coeff(F[m], F[n+1], k)
            B = product_coeff(F[m+1], F[n], k)
            q = A - B
            neg += q < 0
            zero += q == 0
            pos += q > 0
            mass += q if 2*k == D else 2*q
            if k == 0:
                assert q == gap * factorial(m) * factorial(n)
            if smallest is None or q < smallest[0]:
                smallest = (q, m, n, k)
            if best is None or q * best[1] < best[0] * B:
                best = (q, B, m, n, k)
            if q < 0 and witness is None:
                witness = (m, n, k, D-k, A, B, q)
        assert mass == (m+1)**m * (n+2)**(n+1) - (m+2)**(m+1) * (n+1)**n
    q, B, m, n, k = best
    print("gap", gap, "half-scan (-,0,+)", (neg, zero, pos),
          "full coefficients covered", covered,
          "minimum Q-coefficient / subtracted coefficient", Fraction(q, B),
          "at (m,n,k)", (m, n, k))
print("smallest (coefficient,m,n,k):", smallest)
print("first negative (m,n,a-degree,b-degree,A,B,A-B):", witness)
```
