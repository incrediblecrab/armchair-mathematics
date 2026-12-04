```python
import sympy as s
from functools import lru_cache

x, y, z = X = s.symbols("x y z", real=True)
# Each field is represented by its polynomial coefficient times exp(-|X|^2/2).
def grad(P):
    return s.Matrix(3, 3, lambda i, j: s.expand(s.diff(P[i], X[j]) - X[j]*P[i]))

def curl(P):
    J = grad(P)
    return s.Matrix([J[2,1]-J[1,2], J[0,2]-J[2,0], J[1,0]-J[0,1]]).applyfunc(s.expand)

@lru_cache(None)
def moment(n, k):
    if n % 2:
        return s.Integer(0)
    return s.factorial2(n-1) / s.Integer(k)**(n//2)

# Integral against exp(-k|X|^2/2), divided by (2*pi/k)^(3/2).
def mean(p, k):
    return s.factor(sum(c*s.prod(moment(n,k) for n in powers)
                        for powers, c in s.Poly(p,*X).terms()))

u = curl(s.Matrix([-y*z, x*z, 0]))
w = curl(u)
if mean(w.dot(grad(u)*w),3) < 0:
    u, w = -u, -w

Du, Dw = grad(u), grad(w)
assert s.expand(Du.trace()) == 0
E, Z, D = mean(u.dot(u),2), mean(w.dot(w),2), mean(sum(e**2 for e in Dw),2)
S = mean(w.dot(Du*w),3)
assert E > 0 and Z > 0 and D > 0 and S > 0
assert mean(sum(e**2 for e in Du),2) == Z
print("u/g =", list(map(s.factor,u)), "omega/g =", list(map(s.factor,w)))
print("E,Z,D divided by pi^(3/2):", E,Z,D)
print("S divided by (2*pi/3)^(3/2):", S)
print("lambda'/lambda^3 divided by nu:", 2*Z/E)
p, q = {x:1,y:0,z:1}, {x:0,y:1,z:1}
print("omega(p)/g(p), omega(q)/g(q):", list(w.subs(p)), list(w.subs(q)))

# Residual of the vorticity equation for A*lambda*u(lambda*x), divided
# by A*lambda^4, is nu*L*g + A*N*g^2 at the similarity coordinate.
lapw = s.Matrix([sum(s.diff(Dw[i,j],X[j])-X[j]*Dw[i,j] for j in range(3))
                 for i in range(3)])
L = (2*Z/E*(2*w + Dw*s.Matrix(X)) - lapw).applyfunc(s.factor)
N = (Dw*u - Du*w).applyfunc(s.factor)
print("residual on (r,0,1), component 2, coefficients of nu*g and A*g^2:",
      s.factor(L[1].subs({y:0,z:1})), s.factor(N[1].subs({y:0,z:1})))
```
