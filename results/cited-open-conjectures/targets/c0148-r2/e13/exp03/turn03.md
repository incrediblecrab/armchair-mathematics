```python
import sympy as s
from itertools import combinations

a, H = s.symbols("a H", integer=True, positive=True)
h = a + H
lam = (a-1, s.Integer(2), s.Integer(1))

def fac(x):
    return s.factor(s.cancel(x))

def corner(r, i):
    L = [r[j] + 2-j for j in range(3)]
    return fac(L[i] / (h + i+1-r[i]) * s.prod(
        (L[i]-L[j]-1)/(L[i]-L[j]) for j in range(3) if j != i))

def drop(r, i):
    return tuple(v-int(j == i) for j, v in enumerate(r))

r1 = [corner(lam, i) for i in range(3)]
def r2(i, j):
    return fac(r1[i] * corner(drop(lam, i), j))

# For a>=5 the only two-cell removals are a pair in the long row
# or two cells in distinct rows and distinct columns.
pairs = list(combinations(range(3), 2))
assert all(fac(r2(i,j)-r2(j,i)) == 0 for i,j in pairs)
B1 = fac(h * sum(r1))
B2 = fac(h*(h-1)/2 * r2(0,0) + h**2 * sum(r2(i,j) for i,j in pairs))
U1 = 2*a*H/((a+2)*(a-1)*(h+1))
U2 = 2*H*(H+1)/((a+2)*(a-1)*h*(h+1))
T1, T2 = fac(U1*B1), fac(U2*B2)
M = fac(1-T1+T2)

def infinity(x):
    n, d = [s.Poly(y, a) for y in s.fraction(fac(x))]
    if n.is_zero or n.degree() < d.degree():
        return s.Integer(0)
    assert n.degree() == d.degree()
    return fac(n.LC()/d.LC())

print("Single-removal ratios (q=1):", r1)
print("Long-row ratios r1/a, r11/a^2:", infinity(r1[0]/a), infinity(r2(0,0)/a**2))
for label, x in [("N1 mass/N0 mass",T1), ("N2 mass/N0 mass",T2), ("signed mass/N0 mass",M)]:
    lim = infinity(x)
    print(label, "limit =", lim, "; 1/a correction =", infinity(a*(x-lim)))
print("Finite signed mass ratio (a>=5):", M)

D = h*(a+4) + a*(a-1)/2 + 1 - (a+2)
lo = (a-1)*(a-2)/2 + 1
common_degree = (a-3)*(a-4)/2
print("Residual degree span after common q^lo [a-3]!:", s.expand(D-2*lo-common_degree))
j = s.symbols("j", integer=True)
print("Variance of [a-3]! at q=1:", s.factor(s.summation((j**2-1)/12,(j,1,a-3))))
```
