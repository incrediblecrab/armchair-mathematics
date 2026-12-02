```python
from math import factorial
from fractions import Fraction

limit = 512

def entry(n):
    # [z^i t^j] P_n(z;t,1)/z, for i=0,1 and j=0,1,2.
    s0, s1, s2, d0, d1, d2 = 1, 0, 0, 0, 0, 0
    for h in range(1, n):
        w = n - h
        s0, s1, s2, d0, d1, d2 = (
            h*s0, h*s1+w*s0, h*s2+w*s1,
            h*d0+s0, h*d1+w*d0+s1, h*d2+w*d1+s2,
        )
    return (s0, s1, s2), (d0, d1, d2)

def product_coefficient(n, m):
    s, d = entries[n]
    u, e = entries[m]
    return sum(s[j]*e[2-j] + d[j]*u[2-j] for j in range(3))

entries = [None] + [entry(n) for n in range(1, limit+4)]
H = [Fraction(0)]
for j in range(1, limit+3):
    H.append(H[-1] + Fraction(1, j))

for v in (1, 2):
    counts = [0, 0, 0]
    for n in range(1, limit+1):
        m = n+v
        if n+m-4 < 0:
            continue
        plus = product_coefficient(n, m+1)
        minus = product_coefficient(n+1, m)
        C = plus-minus
        counts[(C > 0) - (C < 0) + 1] += 1
        if n <= 5 or C < 0:
            print("N,v,b-exponent,plus,minus,C:", n,v,n+m-4,plus,minus,C)
        if n >= 3:
            lower = v*(n-1)*factorial(n-1)*factorial(m-1)*(v*(H[n-1]+H[m-1]-2)-1)
            assert C >= lower > 0, (n, v)
        if n in (16, 64, 256, 512):
            print("N,v,floor(10^6*C/plus):", n,v,10**6*C//plus)
    print("v,negative/zero/positive:", v,counts)
```
