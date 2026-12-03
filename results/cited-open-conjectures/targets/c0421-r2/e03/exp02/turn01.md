```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
import numpy as np
import sympy as s

# Coefficients in descending order, divided by the leading coefficient.
J = 6
b = [F(1)] + [F(0)] * J
for r in (F(-5, 3), F(-2, 3), F(1, 3)):
    a = [F(1)]
    for j in range(1, J + 1):
        a.append(-a[-1]*(r-2*j+2)*(r-2*j+1)/(2*j*(2*r-2*j+1)))
    b = [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(J+1)]
h1 = b[2] - b[1]**2
H = s.Matrix(3, 5, lambda i, j: b[i+j])
h2 = H[:, :3].det()
minors = [H[:, cols].det() for cols in combinations(range(5), 3)]
g = 0
for h in minors:
    g = gcd(g, int(h.p))
den = lcm(*(v.denominator for v in b))
print("b[0:5] =", b[:5])
print("one-hole obstruction =", h1)
print("two-hole determinant =", h2, "numerator factors =", s.factorint(h2.p))
print("all 3x3 minors: numerator gcd =", s.factorint(g),
      "coefficient denominator primes =", sorted(s.factorint(den)))

# y=P_m, v=P_(m-1), P_(m+1)=2v-xy. In the cubic basis y^(3-i)v^i,
# delta=3(1-x^2)d/dx has delta(y)=2xy-2v and delta(v)=2y-2xv.
x, d = s.symbols("x d")
rows = [[0, -x, 2, 0]]
for t in range(4):
    row = rows[-1]
    out = [3*(1-x*x)*s.diff(f,x) + 2*(3-2*i)*x*f for i,f in enumerate(row)]
    for i, f in enumerate(row):
        if i < 3:
            out[i+1] -= 2*(3-i)*f
        if i > 0:
            out[i-1] += 2*i*f
    rows.append(list(map(s.expand, out)))
A = s.Matrix(rows)
a = [(-1)**i * A.minor_submatrix(i, 0).det() for i in []]  # maximal minors below
a = [(-1)**i * A.extract([j for j in range(5) if j != i], range(4)).det(method="domain-ge")
     for i in range(5)]
common = s.gcd_list(a)
a = [s.cancel(v/common).expand() for v in a]
assert all(s.expand(v) == 0 for v in s.Matrix([a])*A)
shift = max(int(s.degree(v, x))+i for i,v in enumerate(a) if v != 0)
mult = s.factor(sum(v.coeff(x, shift-i)*(-3)**i*s.rf(d,i) for i,v in enumerate(a)))
print("annihilator coefficients in ascending delta order =", [s.factor(v) for v in a])
print("shift =", shift, "leading multiplier =", mult, "at -1 =", mult.subs(d,-1))
print("leading delta coefficient content =", s.Poly(a[4], x).clear_denoms()[1].content())

def scan(p):
    k, n = (p-5)//6, (p-1)//2
    I = (2*k, 2*k+1, 2*k+2)
    c = np.array([u for u in range(1,p) if pow(u,n,p) == p-1], dtype=np.int64)
    prev, cur = np.ones_like(c), np.ones_like(c)
    vals = {0: prev, 1: cur}
    for r in range(1,I[-1]):
        nxt = (((2*r+1)*(c if r%2 else 1)*cur-r*prev) % p)*pow(r+1,-1,p) % p
        prev, cur = cur, nxt
        if r+1 in I:
            vals[r+1] = cur
    hits = np.stack([vals[r] == 0 for r in I])
    assert not np.any(hits.sum(axis=0) > 1)
    z = tuple(map(int, hits.sum(axis=1)))
    U = n - sum(z)
    return p, I, z, U, n

data = [scan(p) for p in s.primerange(5,2001) if p%6 == 5]
print("first primes: (p,I,individual hits,U,n) =", data[:10])
print("family primes through 2000 =", len(data), "hit total =", sum(n-u for _,_,_,u,n in data),
      "column total =", sum(n for *_,n in data))
print("smallest U/n =", min(data, key=lambda a: F(a[3],a[4])))
print("largest single-prime hit count =", max(data,key=lambda a: a[4]-a[3]))
print("U<=2 cases =", [a for a in data if a[3] <= 2])
print("p>7+10U violations =", [a for a in data if a[0] > 7+10*a[3]])
```
