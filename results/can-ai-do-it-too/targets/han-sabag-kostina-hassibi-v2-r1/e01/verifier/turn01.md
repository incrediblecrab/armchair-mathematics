```python
import sympy as s

p, g, j = s.symbols("p g j", real=True)
m = s.symbols("m", integer=True, positive=True)
B, H = s.diag(s.Rational(1, 2)), s.eye(1)
P, G, J = s.diag(p), s.Matrix([[g]]), s.diag(j)

rhs = B*J*B - G.T*(s.eye(1) + H*P*H).inv()*G + B*G.T*G*B
residual = (J - rhs)[0, 0]
slope = s.factor(s.diff(residual, j))
assert slope != 0 and not slope.free_symbols
solution = s.factor(-residual.subs(j, 0) / slope)
print("Coefficient of j:", slope, "; unique j:", solution)

unit = solution.subs(g, 1)
assert s.factor(solution - g**2 * unit) == 0
powers = s.solve_univariate_inequality(unit > 0, p, relational=False)
powers = powers.intersect(s.Interval(0, s.oo))
print("Feasible powers (g=0 gives j=0; otherwise g^2>0):", powers)
print("j at infimum for arbitrary g:", solution.subs(p, powers.inf))

pm = 3 + 1/m
jm = 1/(3*(4*m + 1))
r = s.factor(residual.subs({p: pm, g: 1, j: jm}))
trace = P.trace().subs(p, pm)
print("Family residual:", r, "; j_m:", solution.subs({p: pm, g: 1}).factor())
print("Trace decrement:", s.factor(trace - trace.subs(m, m+1)))
print("Trace limit:", s.limit(trace, m, s.oo))
assert r == 0 and jm.is_positive and pm.is_positive
assert s.limit(trace, m, s.oo) == powers.inf and not powers.contains(powers.inf)
```
