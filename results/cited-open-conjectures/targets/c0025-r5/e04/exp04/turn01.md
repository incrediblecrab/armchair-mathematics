```python
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate
from math import prod

N = 17

def partitions(n, top):
    if n == 0:
        yield ()
    for j in range(min(n, top), 0, -1):
        for rest in partitions(n - j, j):
            yield (j,) + rest

def weight(p):
    heights = [sum(j >= i for j in p) for i in range(1, max(p, default=0) + 1)]
    c = 2 ** sum(h*h for h in heights)
    for m in Counter(p).values():
        c *= prod(1 - F(1, (-2)**k) for k in range(1, m + 1))
    return F(1, c)

def mul(x, y, limit):
    out = [F(0)] * (limit + 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y[:limit + 1 - i]):
            out[i+j] += a*b
    return out

def cube(x, limit):
    return mul(mul(x, x, limit), x, limit)

A, B = [], []
for n in range(N + 1):
    a = b = F(0)
    for p in partitions(n, n):
        w = weight(p)
        a += w
        if 1 not in p:
            b += w
    A.append(a)
    B.append(b)

R = []
for k in range(N + 1):
    R.append(B[k] - sum(A[i]*R[k-i] for i in range(1, k+1)))
delta = list(accumulate(cube(R, N)))
assert delta[5] == F(5593, 12672)

for n in (5, 7, 11, 13, 17):
    d = delta[n]
    size = 2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(2, n+1))
    D = d*size
    assert D.denominator == 1
    print("n =", n, "degree =", 2**(n-1)*(2**n+1)//3,
          "delta =", d, "approx =", float(d),
          "325a-89b =", 325*d.numerator - 89*d.denominator)
    if n == 11:
        print("|G| =", size, "D =", D, "mass beyond odd prime powers =", d-F(62,683))

# Uniform certificate: h_n = [z^n] (1/A)^3/(1-z) counts elements
# with none of the three scalars as eigenvalues in the full unitary group.
# The unitary unipotent count gives A_n = 2^(-n)/prod_{i<=n}(1-(-2)^(-i)).
# Euler's product then gives the following coefficients of E = 1/A.
E = [F(1)]
for j in range(1, N+1):
    E.append(E[-1] * F((-1)**j, 2**j - (-1)**j))
assert mul(A, E, N) == [1] + [0]*N

# Each successive absolute coefficient ratio is <= 1/3, so ||E||_1 <= 3/2.
# For T = E through degree 3, ||E-T||_1 <= (3/2)|E_4|.
# The l1 error on the cube bounds the error on every partial sum.
T = E[:4]
error = 3 * F(3,2)**2 * F(3,2) * abs(E[4])
prefix = list(accumulate(cube(T, 9)))
floor = min(prefix[4:]) - error  # the polynomial prefix is constant after 9
print("min truncated prefix for m>=4 =", min(prefix[4:]),
      "cube error <=", error, "h_m >=", floor)
assert floor > F(1, 6)

# Disjoint derangements: no scalar eigenvalue, or just one of the
# three scalars with primary partition exactly (2) or exactly (3).
# Removing that primary part leaves a scalar-free complement.
uniform = (1 + 3*weight((2,)) + 3*weight((3,))) * F(1, 6)
print("uniform lower bound for n>=7, 3 not dividing n:", uniform,
      "gap over 89/325:", uniform-F(89,325))
assert uniform > F(89, 325)
```
