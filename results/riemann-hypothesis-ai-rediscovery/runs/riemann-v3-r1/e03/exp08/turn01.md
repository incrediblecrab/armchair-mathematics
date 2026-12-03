```python
import sympy as S

t, y = S.symbols("t y", real=True)
# With y = (s - 1/2)^2 the quartet folds to this quadratic.
F = (y + 1 + t**2)**2 - 4*t**2*y
L = S.diff(F, y)/F
m = [S.factor((-1)**j * S.diff(L, y, j).subs(y, 0)/S.factorial(j))
     for j in range(3)]
det = S.factor(m[0]*m[2] - m[1]**2)
assert S.factor(det + 16*t**2/(1+t**2)**6) == 0
print("folded moments:", m, "determinant:", det)

roots = [S.Rational(1, 2) + e*S.Rational(1, 10) + f*S.I
         for e in (-1, 1) for f in (-1, 1)]
w = [S.simplify(1 - 1/rho) for rho in roots]
lam = [S.expand_complex(sum(1-z**n for z in w)).simplify() for n in range(4)]
b = [lam[n+1] - 2*lam[n] + lam[abs(n-1)] for n in range(3)]
T = S.Matrix(3, 3, lambda i, j: b[abs(i-j)])
v = S.Matrix([5, -6, 5])
q = (v.T*T*v)[0]
assert q == -S.Rational(144131675, 119823157)
print("circle coordinates:", w, "Li prefix:", lam)
print("Toeplitz first row:", b, "quadratic form:", q)
```
