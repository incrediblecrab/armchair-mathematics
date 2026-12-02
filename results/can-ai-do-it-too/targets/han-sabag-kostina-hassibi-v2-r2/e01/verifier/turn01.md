```python
import sympy as s

x, g, j = s.symbols("x g j", real=True)
m = s.symbols("m", integer=True, positive=True)
A, H = s.diag(2), s.diag(1)
B = A.inv()
Pi, G, J = s.diag(x), s.Matrix([[g]]), s.diag(j)

rhs = B*J*B - G.T*(s.eye(1) + H*Pi*H).inv()*G + B*G.T*G*B
residual = (J - rhs)[0, 0]
L, r = s.linear_eq_to_matrix([residual], [j])
solution = s.factor(L.LUsolve(r)[0])
assert s.factor(residual.subs(j, solution)) == 0
print("B:", B, "coefficient of j:", L[0], "unique j:", solution)

unit = solution.subs(g, 1)
assert s.factor(solution - g**2 * unit) == 0
powers = s.solve_univariate_inequality(unit > 0, x, relational=False,
                                       domain=s.Interval(0, s.oo))
print("feasible traces for nonzero g:", powers, "; j for g=0:", solution.subs(g, 0))
print("infimum:", powers.inf, "; j there for arbitrary g:", solution.subs(x, powers.inf))

Pi_m = s.diag(3 + 1/m)
trace_m = Pi_m.trace()
j_m = s.factor(solution.subs({x: trace_m, g: 1}))
assert s.factor(residual.subs({x: trace_m, g: 1, j: j_m})) == 0
print("j_m:", j_m, "; strictly positive:", j_m.is_positive)
print("trace limit:", s.limit(trace_m, m, s.oo), "; slack under cap 4:", s.factor(4 - trace_m))
```
