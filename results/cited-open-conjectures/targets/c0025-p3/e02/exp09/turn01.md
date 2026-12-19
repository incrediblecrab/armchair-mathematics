```python
from fractions import Fraction as F
from itertools import accumulate
from math import gcd

M = 10
N = 3 * M
target = F(89, 325)

def P(a, n):
    p = [F(1)]
    for j in range(1, n + 1):
        p.append(p[-1] / ((-a)**j - 1))
    return p

def mul(a, b, n):
    c = [F(0)] * (n + 1)
    for i, x in enumerate(a):
        for j in range(min(len(b), n + 1 - i)):
            c[i + j] += x * b[j]
    return c

p, b = P(2, N), P(8, M)
r = [p[0]] + [p[j] + p[j-1]/3 for j in range(1, N + 1)]
partial = list(accumulate(mul(mul(r, r, N), r, N)))
delta = {m: partial[3*m] + 2*(b[m] + b[m-1]/27) for m in range(1, M + 1)}

# Independent count in U(n,2), keeping all three determinant fibers.
# A scalar primary component of dimension j has normalized mass
# (# unipotents in U(j,2))/|U(j,2)| and determinant lambda**j.
order = [1]
for j in range(1, N + 1):
    order.append(order[-1] * 2**(j-1) * (2**j - (-1)**j))
h = [F(2**(j*(j-1)), order[j]) for j in range(N + 1)]
mass = [[F(1), F(0), F(0)]] + [[F(1, 3)] * 3 for _ in range(N)]
for e in range(3):
    without = []
    for n in range(N + 1):
        without.append([
            mass[n][k] - sum(h[j]*without[n-j][(k-e*j) % 3]
                             for j in range(1, n + 1))
            for k in range(3)
        ])
    assert all(x >= 0 for row in without for x in row)
    # Restore only dimensions 0 and 1: a larger scalar primary
    # component always contains an isotropic eigenline.
    mass = [[without[n][k] + (h[1]*without[n-1][(k-e) % 3] if n else 0)
             for k in range(3)] for n in range(N + 1)]

for m, d in delta.items():
    n = 3*m
    assert d == 3*mass[n][0]
    G = order[n] // (3*gcd(n, 3))
    D = d*G
    assert D.denominator == 1
    if m <= 3:
        degree = (2**n - (-1)**n)*(2**(n-1) - (-1)**(n-1)) // 3
        print(f"m={m}: degree={degree}, |PSU|={G}, D={D}, delta={d}")
print("floor(10^6 * delta), m=2..10:", [int(10**6*delta[m]) for m in range(2, M+1)])

# Uniform certificate with L=1-2t^2/9. From p[3] onward the
# absolute successive coefficient ratios are at most 1/15.
assert r[:4] == [1, 0, F(-2, 9), F(-2, 81)]
E = abs(r[3]) + F(15, 14)*(abs(p[4]) + abs(p[3])/3)
B = 2*(abs(b[2]) + abs(b[1])/27)
U = F(4, 3)
assert E < F(1, 32) and 1 + abs(r[2]) + E < U
assert 3*U**2*E < F(1, 6) and B < F(1, 80)
bound = F(7, 9)**3 - F(1, 6) - F(1, 80)
print("all m>=2: delta >", bound, "; margin over target =", bound-target)
assert bound > target

# Sharpen to locate the family minimum. For m>=4 the partial sum
# includes the entire cube of T=sum(r[j]t^j, j=0..4).
# From p[4] onward the absolute successive ratios are at most 1/33.
E4 = F(33, 32)*(abs(p[5]) + abs(p[4])/3)
assert sum(map(abs, r[:5])) + E4 < U
bound4 = sum(r[:5])**3 - 3*U**2*E4 - 2*(abs(b[4]) + abs(b[3])/27)
print("all m>=4: delta >=", bound4)
assert delta[1] == F(1, 9) and delta[2] == F(4453, 10395)
assert min(bound4, delta[3]) > delta[2] > target
print("minimum for simple parameters: m=2, delta =", delta[2],
      "; exact margin =", delta[2]-target)
```
