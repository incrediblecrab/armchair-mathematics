```python
import sympy as s

p, g, j = s.symbols("pi gamma j", real=True)
m = s.symbols("m", integer=True, positive=True)
B, H = s.diag(s.Rational(1, 2)), s.eye(1)
Pi, G, J = s.diag(p), s.diag(g), s.diag(j)

rhs = B*J*B - G.T*(s.eye(1) + H*Pi*H).inv()*G + B*G.T*G*B
residual = (J - rhs)[0, 0]
solution = s.factor(s.solve(residual, j)[0])
weight = solution.subs(g, 1)
assert s.factor(solution - g**2 * weight) == 0
powers = s.solve_univariate_inequality(weight > 0, p, relational=False)
powers = powers.intersect(s.Interval(0, s.oo))

family = {g: 1, p: 3 + 1/m}
jm = s.factor(solution.subs(family))
trace = Pi.trace().subs(family)
print("A:", B.inv(), "coefficient of j:", residual.diff(j), "unique j:", solution)
print("feasible traces for nonzero gamma:", powers, "j for gamma=0:", solution.subs(g, 0))
print("family j:", jm, "positive:", jm.is_positive,
      "equation (23) residual:", s.factor(residual.subs(family).subs(j, jm)))
print("trace:", trace, "limit:", s.limit(trace, m, s.oo),
      "j at infimum for arbitrary gamma:", solution.subs(p, powers.inf))
```
