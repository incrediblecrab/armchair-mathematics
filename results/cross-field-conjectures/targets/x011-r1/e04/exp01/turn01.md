```python
from fractions import Fraction as F
from math import comb
import sympy as sp

n, x = sp.symbols("n x", positive=True)
p100 = F(comb(100, 50), 2**100)
b100 = 100 * p100**2
assert b100 > F(5, 8)

# For even n, beta_n = n*p_n and p_{n+2}/p_n = (n+1)/(n+2).
b_ratio = (n + 2) / n * ((n + 1) / (n + 2))**2
assert sp.factor(b_ratio - 1) == 1 / (n * (n + 2))
print("b100 - 5/8 =", b100 - F(5, 8))
print("b_{n+2}/b_n - 1 =", sp.factor(b_ratio - 1))
print("Thus p_{K+1}/p_n <= sqrt(n/(K+1)) <= 1/sqrt(x).")

# tau = c(b)*(1+x)*h/sqrt(n), c(b) = (1/sqrt(b)+1/b)/2.
# At b=5/8 the coefficient is sqrt(2/5)+4/5; c is decreasing.
C = F(23, 16)
assert C > F(4, 5) and (C - F(4, 5))**2 > F(2, 5)

# The absolute odd-atom weights are <= 2*p_{K+1}.
# Midpoint convexity on bins of length 2 bounds the sum by half the integral.
z, t = sp.symbols("z t", positive=True)
assert sp.integrate((t-z)**2, (z, 0, t)) / (2*t) == t**2 / 6

g = (1+x)**2 * (1-x) / sp.sqrt(x)
assert sp.factor(2*x*(1-x**2)*sp.diff(g, x)/g) == -5*x**2+2*x-1
assert sp.expand(5*(x-sp.Rational(1,5))**2 + sp.Rational(4,5)) == 5*x**2-2*x+1

# m = 2*floor((h-1)/2) >= max(2,h-3). For h >= 6,
# h/(h-3) decreases. For 3 <= h <= 6, h/m <= 6/2.
bands = [
    ("[3,6]",    F(94,100), F(3)),
    ("[6,12]",   F(88,100), F(6,3)),
    ("[12,24]",  F(76,100), F(12,9)),
    ("[24,inf)", F(5,8),    F(24,21)),
]
for band, x0, hm in bands:
    # Certify C^2 * g(x) * h/m < 3 by squaring at its upper bound.
    margin = 9*x0 - (C**2 * (1+x0)**2 * (1-x0) * hm)**2
    assert margin > 0
    print(band, "x >=", x0, "h/m <=", hm, "squared-test margin =", margin)

assert 2*C*3/10 < 1 and 2*C/10 < 1
print("1 <= h < 3: tau <", 2*C*3/10, "< 1; rounding to n-1 costs nothing.")
print("0 < h < 1: tau/h <=", 2*C/10, "< 1; min|R_{n-1}+(1-h)e| = h.")
print("h=0: tau=0, limiting f_0=abs, E f_0=beta_n.")
print("Tail arithmetic certified for every even n >= 100; finite cases not yet tested.")
```
