```python
import sympy as s
from itertools import product

B = s.diag(s.Rational(1, 2), s.Rational(2, 3))
H = s.diag(2, 1)
Pi = s.diag(s.Rational(5, 4), s.Rational(3, 5))
G = s.Matrix([[9, 5], [4, 6]])

def solve23(G, D):
    R = B*G.T*G*B - G.T*D*G
    return s.Matrix(2, 2, lambda r, c: s.factor(R[r,c] / (1 - B[r,r]*B[c,c])))

D = (s.eye(2) + H*Pi*H).inv()
J = solve23(G, D)
print("D =", D, "J =", J, "det(J) =", J.det(), "trace(Pi) =", Pi.trace())
assert J - B*J*B + G.T*D*G - B*G.T*G*B == s.zeros(2)
assert J[0,0] > 0 and J.det() > 0

p = s.symbols("p1 p2", nonnegative=True)
x, y = s.symbols("x y", real=True, nonzero=True)
Ds = (s.eye(2) + H*s.diag(*p)*H).inv()
bounds = []
for i, j in product(range(2), repeat=2):
    S = s.zeros(2)
    S[i,0], S[j,1] = x, y
    K = solve23(S, Ds)
    if i == j:
        f = s.factor(K.det() / (x*y)**2)
        print("Shared row", i+1, ": det/(xy)^2 =", f,
              "; necessary:", s.solve_univariate_inequality(f > 0, p[i]))
        bounds.append(max(s.solve(f, p[i])))
    else:
        assert K[0,1] == 0
        cutoffs = [s.solve(K[r,r], p[row])[0] for r, row in enumerate((i,j))]
        print("Distinct rows", (i+1, j+1), ": powers in column order must exceed",
              cutoffs, "; trace must exceed", sum(cutoffs))
        bounds.append(sum(cutoffs))

# Show the least sparse bound is sharp by approaching it from above.
t = s.symbols("t", positive=True)
Pt = s.diag(s.Rational(3,4) + t, s.Rational(5,4) + t)
Kt = solve23(s.eye(2), (s.eye(2) + H*Pt*H).inv())
assert Kt[0,0].is_positive and Kt[1,1].is_positive and Kt[0,1] == 0
assert s.limit(Pt.trace(), t, 0) == min(bounds)
print("Sparse infimum =", min(bounds), "; gap above dense witness =", min(bounds) - Pi.trace())
```
