```python
from math import factorial, gcd

d, r = 10000, 5000

def jets(p):
    # Coefficients through s^3, scaled by (j!)^p.
    # p=2: complete graph (Example 3.5); p=1: cross polytope (Example 3.3).
    prev2 = (1, 0, 0, 0)
    prev1 = (1, 2, 0, 0)
    for j in range(2, d + 1):
        a = j**p - (j - 1)**p
        b = (j - 1)**(2*p)
        curr = tuple(a * (prev1[k] + (2*prev1[k-1] if k else 0))
                     + b * prev2[k] for k in range(4))
        if j == d:
            return curr, prev2
        prev2, prev1 = prev1, curr

A, _ = jets(2)
C, C2 = jets(1)
f = factorial(d)
q = f*f
assert A[0] == q and C[0] == f and d*(d-1)*C2[0] == f

# (Q,V,U,T) = q times the four coefficients of H.
Q, V, U, T = (a - (r//2)*f*(c - d*(d-1)*c2)
              for a, c, c2 in zip(A, C, C2))
assert Q == q
N = (12*T + 9*V)*q*q - 12*V*U*q + 4*V**3
D = q**3
g = gcd(N, D)
N, D = N//g, D//g
print("Exact comparison -60*D < N < -30*D:", -60*D < N < -30*D)
scale = 10**12
print("floor(10^12 W), ceil(10^12 W):", scale*N//D, -((-scale*N)//D))
print("Reduced |numerator| and denominator bit lengths:", abs(N).bit_length(), D.bit_length())
```
