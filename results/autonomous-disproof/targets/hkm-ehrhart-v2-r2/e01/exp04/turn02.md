```python
from math import factorial, gcd

d, r = 10000, 5000

def jets(p):
    # (j!)^p times the coefficients of 1,s,s^2,s^3 in Example 3.3
    # (p=1, cross polytope) or Example 3.5 (p=2, complete graph).
    older, old = (1, 0, 0, 0), (1, 2, 0, 0)
    for j in range(2, d + 1):
        a, b = j**p - (j-1)**p, (j-1)**(2*p)
        xold = (old[0], *(old[k] + 2*old[k-1] for k in (1, 2, 3)))
        new = tuple(a*x + b*y for x, y in zip(xold, older))
        if j == d:
            return new, older
        older, old = old, new

A, _ = jets(2)
C, C2 = jets(1)
f = factorial(d)
q = f*f
assert (A[0], C[0], C2[0]*d*(d-1)) == (q, f, f)

Q, V, U, T = (a - (r//2)*f*(c - d*(d-1)*e)
              for a, c, e in zip(A, C, C2))
assert Q == q
N = (12*T + 9*V)*q*q - 12*V*U*q + 4*V**3
D = q**3
print("-60D < N < -30D:", -60*D < N < -30*D)
print("floor(10^12 W), ceil(10^12 W):", (10**12*N)//D, -((-10**12*N)//D))
g = gcd(N, D)
print("reduced bit lengths (|numerator|, denominator):",
      abs(N//g).bit_length(), (D//g).bit_length())
```
