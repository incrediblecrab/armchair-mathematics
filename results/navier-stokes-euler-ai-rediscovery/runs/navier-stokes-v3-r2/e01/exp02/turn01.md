```python
import sympy as S

# For a radial cutoff h(r), put d = r*h'(r)/3, e = r*d'(r).
# Then u0/A = (h+d)*M*X - d*(n.T*M*n)*X, n = X/r.
h, d, e, s, c = S.symbols("h d e s c", real=True)
M = S.Matrix([[-S.Rational(1,2), -1, 0],
              [1, -S.Rational(1,2), 0], [0, 0, 1]])
n = S.Matrix([s, 0, c])  # axial symmetry; c = cos(theta)
q = (n.T*M*n)[0]
G = ((h+d)*M - d*q*S.eye(3) + (3*d+e)*(M*n)*n.T
     - (e-2*d)*q*n*n.T - d*n*((M+M.T)*n).T)
Q = S.rem(S.expand((G*G).trace()), s**2+c**2-1, s)
assert s not in Q.free_symbols
# -Delta p = A^2 Q. The zz Hessian of the Newton potential at
# zero has a local contribution -A^2 Q(0)/3 and this shell weight.
W = S.expand(S.integrate((3*c**2-1)*Q, (c,-1,1))/2)
print("Q in the affine core:", S.simplify(Q.subs({h:1,d:0,e:0})))
print("shell weight for dr/r:", S.collect(W, [h,e,d]))
# Integrate by parts in log r, using h(-infty)=1, h(+infty)=0,
# dh/dlog r=3d, dd/dlog r=e, and d zero at both ends.
J = S.symbols("J", nonnegative=True)  # integral d^2 dr/r
integrals = {h*d:-S.Rational(1,6), h*e:-3*J, d*e:0, d**2:J}
ans = -S.trace(M*M)/3
for powers, coeff in S.Poly(W,h,d,e).terms():
    ans += coeff * integrals[h**powers[0]*d**powers[1]*e**powers[2]]
print("canonical p_zz(0)/A^2:", S.factor(ans))
print("candidate w''(0)/A^3 = -2 p_zz(0)/A^2:", S.factor(-2*ans))
```
