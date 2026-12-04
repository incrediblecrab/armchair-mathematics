```python
import sympy as sp
from itertools import combinations

x, y = sp.symbols("x y")
v = y + x**2
b = x + v**2
F = v + b**2
Fx, Fy = F.diff(x), F.diff(y)

# A filtration-preserving D has, after setting any extra variables to zero,
# one of the following shapes:
# wx <= wy: Dx=P(x)+e*y, Dy=Q(x)+d*y (allows the equal-weight case).
# wx >  wy: Dx=P(y)+d*x, Dy=Q(y).
# Find sparse rational certificates forcing c=0 in Dx*Fx+Dy*Fy=c+lam*F.
def certificate(points, unknowns, velocity):
    c, lam = unknowns[-2:]
    rows = []
    for X, Y in points:
        sub = {x:X, y:Y}
        U, V = velocity(X, Y)
        residual = (Fx.subs(sub)*U + Fy.subs(sub)*V - c - lam*F.subs(sub)).expand()
        rows.append([residual.coeff(z) for z in unknowns])
    M = sp.Matrix(rows)
    target = sp.eye(len(unknowns))[:, -2]
    for k in range(1, min(len(points), len(unknowns))+1):
        solutions = []
        for inds in combinations(range(len(points)), k):
            A = M[list(inds), :].T
            sol = sp.linsolve((A, target))
            if sol is sp.EmptySet:
                continue
            coeff = list(next(iter(sol)))
            if any(not t.is_Rational or t == 0 for t in coeff):
                continue
            assert A*sp.Matrix(coeff) == target
            den = sp.ilcm(*[t.q for t in coeff]) if k > 1 else coeff[0].q
            ns = [int(den*t) for t in coeff]
            solutions.append((max([den]+list(map(abs,ns))), den, list(zip([points[i] for i in inds], ns))))
        if solutions:
            _, den, witness = min(solutions)
            print(f"{den}*c = sum of residuals at (x,y) with integer multipliers:", witness)
            return
    raise AssertionError("no certificate")

p0,q0,p1,q1,e,d,c,lam = sp.symbols("p0 q0 p1 q1 e d c lam")
print("F =", F.expand())
print("wx <= wy:")
certificate([(a,t-a*a) for a in (0,1) for t in (0,1,-1,2,-2)],
            [p0,q0,p1,q1,e,d,c,lam],
            lambda a,t: ((p0,p1)[a]+e*t, (q0,q1)[a]+d*t))
print("wx > wy:")
certificate([(a,0) for a in (0,1,-1,2,-2,3,-3)],
            [p0,d,q0,c,lam], lambda a,t:(p0+d*a,q0))

# Independently verify that F is a coordinate, in every dimension after
# adjoining untouched variables. This example tests necessity, not P itself.
B,T = sp.symbols("B T")
V = T-B**2
X = B-V**2
Y = V-X**2
undo = {x:X,y:Y}
assert b.subs(undo, simultaneous=True).expand() == B
assert F.subs(undo, simultaneous=True).expand() == T
assert X.subs({B:b,T:F}, simultaneous=True).expand() == x
assert Y.subs({B:b,T:F}, simultaneous=True).expand() == y
print("Both compositions for (b,F) and its polynomial inverse are identities.")
```
