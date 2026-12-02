```python
from math import comb, factorial
from fractions import Fraction

N = 35
c = [[0]*(N+1) for _ in range(N+1)]
s = [[0]*(N+1) for _ in range(N+1)]
c[0][0] = s[0][0] = 1
for b in range(1, N+1):
    for k in range(1, b+1):
        c[b][k] = c[b-1][k-1] + (b-1)*c[b-1][k]
        s[b][k] = s[b-1][k-1] + k*s[b-1][k]

def add_product(out, a, b, weight=1, shift=0):
    for j, v in enumerate(a):
        for i, u in enumerate(b):
            out[shift+i+j] += weight*u*v

# F_j is the gamma polynomial of 1+x+...+x^j.
F = [[(-1)**i * comb(j-i, i) for i in range(j//2+1)]
     for j in range(N)]
H, B = [None, [1]], [None, [1]]
for n in range(2, N+1):
    D = n-2
    h = [0]*(D+1)
    g = [0]*(D//2+1)
    a = [0]*((n-1)//2+1)
    for k in range(1, n):
        gap = n-k
        # Aggregate (chi^rev)^sgn over k-block flats, directly from
        # chi=mu*zeta^rev. A j-block partition has S(j,k) coarsenings.
        kernel = [(-1)**(gap+i)*c[n][n-i]*s[n-i][k]
                  for i in range(gap+1)]
        assert sum(kernel) == 0
        q, partial = [], 0
        for u in kernel[:-1]:
            partial -= u
            q.append(partial)
        add_product(h, q, H[k])
        # Independently sum Theorem 4.1 in the gamma basis.
        add_product(g, F[gap-1], B[k], c[n][k])
        if gap >= 2:
            add_product(a, F[gap-2], B[k], c[n][k], 1)
    H.append(h)
    B.append(a)
    assert h[0] == factorial(n-1)
    assert h == [sum(g[j]*comb(D-2*j,i-j)
                     for j in range(min(i,D-i)+1) if 2*j <= D)
                 for i in range(D+1)]
    if n == 10:
        print("n=10 Gamma ascending:", g)
        print("n=10 H* ascending from kernel inversion:", h)
        for t in (Fraction(-1), Fraction(-1,4), Fraction(-1,20), Fraction(0)):
            print("Gamma_10(%s) =" % t, sum(v*t**i for i,v in enumerate(g)))
print("Direct characteristic-kernel inversion equals compact gamma flag sum for n=2..35.")
```
