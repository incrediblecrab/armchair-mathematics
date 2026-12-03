```python
from fractions import Fraction as R
from math import gcd, prod
from collections import Counter

def gl_values(q, n):
    b = [0] + [1 - R(q**gcd(k, 2)-1, q**k-1) for k in range(1, n+1)]
    h = [R(1)]
    for j in range(1, n+1):
        h.append(sum(b[k]*h[j-k] for k in range(1, j+1))/j)
    return [h[0]] + [h[j] + h[j-1] for j in range(1, n+1)]

g = gl_values(3, 20)
s1, s2, s3 = [R(2, 3**(4*j)-1) for j in (1, 2, 3)]
minimum = g[12] - (s1**3 - 3*s1*s2 + 2*s3)/6

# Independent class count for (12,3): keys are (dimension, determinant parity).
N = 12
def partitions(n, cap):
    if n == 0:
        yield ()
    for i in range(1, min(n, cap)+1):
        for rest in partitions(n-i, i):
            yield (i,) + rest

def centralizer(Q, partition):
    ms = list(Counter(partition).values())
    e = sum(min(a, b) for a in partition for b in partition)
    e -= sum(m*(m+1)//2 for m in ms)
    return Q**e * prod(Q**i-1 for m in ms for i in range(1, m+1))

def mul(a, b):
    c = {}
    for (i,u), x in a.items():
        for (j,v), y in b.items():
            if i+j <= N:
                key = (i+j, u^v)
                c[key] = c.get(key, 0) + x*y
    return c

classes = {(0,0): R(1)}
irreducibles = {}
for k in range(1, N+1):
    counts = [(3**k-1)//2]*2
    for e in range(1, k):
        if k % e == 0:
            for v, m in enumerate(irreducibles[e]):
                counts[(v*(k//e)) % 2] -= e*m
    assert min(counts) >= 0 and all(m % k == 0 for m in counts)
    irreducibles[k] = tuple(m//k for m in counts)
    if k < 3:
        continue
    for v, m in enumerate(irreducibles[k]):
        a = {(k*j, (v*j) % 2): sum(R(1, centralizer(3**k, p))
                                      for p in partitions(j, j))
             for j in range(N//k+1)}
        while m:
            if m % 2:
                classes = mul(classes, a)
            m //= 2
            if m:
                a = mul(a, a)

no_linear = 2*classes[N, 0]
one_linear = classes[N-1, 0] + classes[N-1, 1]
assert no_linear + one_linear == minimum
print("independent SL class masses, zero/one linear factor:", no_linear, one_linear)
print("exact minimum candidate:", minimum, "gap over target:", minimum-R(89,325))

# h_n(q) increases weakly with q by its nonnegative recurrence.
# The absolute correction in dimension 4r is at most (1/(4*(q*q+1)))**r/r!.
# For q=3 put P=(1-t)H, H=sum h_n t^n. The Euler products give
# sum |P_j|4^j <= exp(4+6) < 3^10, so |GL_d(3)-GL_20(3)| <= 2*3^10/4^20
# for all d>=20, by telescoping GL_(j+1)-GL_j=P_(j+1)+P_j.
bounds = {
    "d=4, q>=7": gl_values(7,4)[4] - R(1,200),
    "d=12, q>=7": g[12] - R(1,6*200**3),
    "d>=20, all admissible q": g[20] - R(2*3**10,4**20) - R(1,120*40**5),
}
for case, bound in bounds.items():
    margin = bound - minimum
    assert margin > R(1,10**8)
    print(case, "floor(10^9 * certified margin over candidate) =", (10**9*margin)//1)
```
