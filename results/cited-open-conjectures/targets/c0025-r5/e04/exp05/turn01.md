```python
from fractions import Fraction as F
from math import gcd, prod

N = 36
target = F(89, 325)
p, a = [F(1)], [F(1)]
for j in range(1, N + 1):
    p.append(p[-1] * F(2**(j-1), 2**j - (-1)**j))
    a.append((F(1, 3) if j == 1 else F(0))
             - sum(p[k] * a[j-k] for k in range(1, j+1)))

# Multiply T by A(z), A(xz), A(x^2 z), with A=(1+z/3)/P.
c = [[F(1), F(0), F(0)]] + [[F(1, 3)] * 3 for _ in range(N)]
for r in range(3):
    c = [[sum(a[k] * c[n-k][(s-r*k) % 3] for k in range(n+1))
          for s in range(3)] for n in range(N+1)]
delta = {n: 3*c[n][0] for n in range(6, N+1, 3)}
assert delta[6] == F(4453, 10395)
for n, d in delta.items():
    order = 2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(2, n+1)) // gcd(3, n)
    D = d * order
    assert D.denominator == 1
    print(n, "delta =", d if n <= 15 else f"{float(d):.12f}", "above target:", d > target)
    if n == 9:
        degree = (2**n - (-1)**n) * (2**(n-1) - (-1)**(n-1)) // 3
        print("degree, |PSU|, D, 325D-89|PSU|:", degree, order, int(D), 325*int(D)-89*order)
print("finite minimum:", min((d, n) for n, d in delta.items()))

# A(z)=(1+z/3) prod_{i>=0}(1-(-1/2)^i z/2).
# Bound A(1)^3 by a finite product and rational tail bounds.
K = 20
v = F(4, 3) * prod(1 - F((-1)**i, 2**(i+1)) for i in range(K))
tail = F(1, 2**K)
lo, hi = (v*(1-tail))**3, (v/(1-tail))**3
scale = 10**6
print("limit bracket, in millionths:", (lo*scale).__floor__(), (hi*scale).__ceil__())

# At radius 2 the absolute coefficient norm of A is at most 10.
# The determinant character filter thus gives |delta_n-A(1)^3| <= 2500/2^n.
floor21 = lo - F(2500, 2**21)
print("all n >= 21 lower bound, rounded down in millionths:", (floor21*scale).__floor__())
print("all multiples 9..18 exceed 3/7:", all(delta[n] > F(3, 7) for n in (9,12,15,18)))
print("tail exceeds 3/7:", floor21 > F(3, 7))
```
