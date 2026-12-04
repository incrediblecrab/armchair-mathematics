```python
import sympy as s

x, y, z, g = s.symbols("x y z g", real=True)
X = s.Matrix([x, y, z])
A = s.Matrix([[-s.Rational(1,2), -g, 0],
              [g, -s.Rational(1,2), 0], [0, 0, 1]])
U, r2 = A*X, X.dot(X)
S = U*U.T
# Quartic particular potential for the quadratic stress inside a ball.
Q = -r2*S/14 + r2**2*(A*A.T)/140
lap = lambda f: sum(s.diff(f, q, 2) for q in X)
assert (Q.applyfunc(lap) + S).applyfunc(s.expand) == s.zeros(3)
Hball = s.expand(sum(s.diff(Q[i,j], X[i], X[j], z, z)
                     for i in range(3) for j in range(3)))
print("ball, required exterior:", Hball, s.expand(-2-Hball))

m = s.symbols("m", real=True)
avg = lambda f: s.factor(s.integrate(s.expand(f), (m, -1, 1))/2)
Y = 3*m**2-1
# n·An and n·A²n at n_z=m.
a = -(1-m**2)/2 + m**2
b = (s.Rational(1,4)-g**2)*(1-m**2) + m**2
# q = phi-grad(chi*h) = chi' (n-3m e_z)/(4*pi*r^3).
B = avg(a-3*m**2)
# Integrate S:Dphi by parts over the transition shell.
surface = avg(a*(-3*Y*a+6*m*(m-m*a)))
volume = avg(Y*b) + avg(b-3*m**2)
shell = s.expand(surface-volume)
print("B times epsilon, shell stress times epsilon^2:", B, shell)
assert s.expand(B-shell+2+Hball) == 0
print("angular factor in squared L2 norm of q:", avg(1+3*m**2))
```
