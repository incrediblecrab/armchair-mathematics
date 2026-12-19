```python
from itertools import product
from math import comb
import sympy as sp

R = sp.Rational
n = 8
signs = list(product((-1, 1), repeat=n))
ties = [s for s in signs if sum(s) == 0]
beta = R(sum(abs(sum(s)) for s in signs), 2**n)
u0 = n / beta**2 - 1
c = R(21, 40)
print("beta, beta^2, u0:", beta, beta**2, u0)
assert beta**2 > R(9, 2) > n // 2

# Squared comparison is valid because w is positive.
w = 2*c*beta**2 - beta
assert w > 0 and w**2 >= n
print("middle slope certificate: w, w^2-8 =", w, w**2-n)

x = sp.symbols("x", real=True)
D = 8 - x**2/8
def tangent(m):
    return c*(D.subs(x, m) + sp.diff(D, x).subs(x, m)*(x-m))

for m in (5, 7):
    assert sp.expand(tangent(m) - c*D - c*(x-m)**2/8) == 0

def expectation(k, ell, t):
    def f(z):
        return abs(z) + max(0, t-abs(z))**2/(2*t)
    return sum(comb(k, j)*f(2*j-k+ell-k) for j in range(k+1))/2**k

caps = {R(9, 2): R(3), R(5): R(13, 5), R(6): R(2), R(7): R(1)}
rows = {}
for k, m, left, right in [(4, 5, R(9, 2), R(5)),
                           (5, 5, R(5), R(6)),
                           (6, 7, R(6), R(7))]:
    for ell in (left, right):
        T, cap = tangent(m).subs(x, ell), caps[ell]
        assert 0 < T <= cap
        E = expectation(k, ell, cap)
        assert E <= beta
        row = (T, cap, E, beta-E)
        assert ell not in rows or rows[ell] == row
        rows[ell] = row
print("ell : (tangent, rounded tangent, expectation, gap to beta)")
for ell, row in rows.items():
    print(ell, ":", row)

p = R(len(ties), 2**n)
alpha = p*n/(n-1)
assert p == beta/n and alpha == R(5, 16)
for i in range(n):
    assert R(sum(s[i]*int(sp.sign(sum(s))) for s in signs), 2**n) == beta/n
    for j in range(i):
        assert R(sum(s[i]*s[j] for s in ties), len(ties)) == -R(1, n-1)
print("tie probability, alpha:", p, alpha)

h, g = sp.symbols("h g", positive=True)  # g = G/h^2 lies in [1/8, 1]
L = alpha/(2*h) + (1-alpha)/(2*(2-h))
a = sp.factor(1 - 2*h*L)
b = sp.factor(R(1, 2) - h*(2-h)*L)
assert sp.cancel(a - R(11, 8)*(1-h)/(2-h)) == 0
assert sp.cancel(b - R(3, 16)*(1-h)) == 0
slack = R(15, 16) - (2*h-g*h**2)*L
assert sp.cancel(slack - ((1-g)*a + g*b + (g-R(1, 8))/2)) == 0
print("shell nonnegative factors:", a, b, "; remaining term (g-1/8)/2")
assert 1+u0 < R(4, 3)**2 and R(15, 16)*(1+R(4, 3)) == beta
print("shell root comparison, squared gap:", R(4, 3)**2-(1+u0))

beta9 = R(sum(comb(9, j)*abs(2*j-9) for j in range(10)), 2**9)
assert beta9 == R(9, 8)*beta
print("deletion: beta_9, S_C(8,2), S_C(9,2):",
      beta9, R(1, 2)+beta/16, R(1, 2)+beta9/18)
```
