```python
import sympy as S

x, y, T, U, V = S.symbols("x y T U V")
d = 1 - T

def equal(a, b):
    assert S.cancel(a - b) == 0, (a, b)

def jac(u, v):
    return S.Matrix([u, v, T]).jacobian([x, y, T]).det()

def elimination_kernel(equations, eliminate, keep, expected):
    G = S.groebner(equations, *eliminate, *keep, order="lex", domain=S.QQ)
    gens = [p.as_expr() for p in G.polys if not p.as_expr().has(*eliminate)]
    H = S.groebner(gens, *keep, order="lex", domain=S.QQ)
    assert H == S.groebner(expected, *keep, order="lex", domain=S.QQ), gens
    return gens

h = 1 + x*T**2
v = x*T + h*y
K = elimination_kernel([U-x, V-v, h], [y, x], [V, U, T],
                       [1+U*T**2, V-U*T])
equal((v-x*T)/h, y)
print("Mixed graph: kernel", K, "; divided coordinate y")

def vj(j):
    return x**2 + d**j*(y-x**2)

for j in [2, 1]:
    equal(x**2 + (vj(j)-x**2)/d, vj(j-1))
    equal(vj(j).subs(T, 0), y)
for j in [2, 1, 0]:
    equal(jac(x, vj(j)), d**j)
print("Conjugated scalar repair: Jacobians (1-T)^2, 1-T, 1")

# Birationality and a scalar Jacobian factor need not yield ANY plane
# coordinate relation on that fiber. The chart is the identity modulo T.
L = d*y + T*x
a = d + T*L
u = x*a
b = d + T*u
v = L*b
equal(u.subs(T, 0), x)
equal(v.subs(T, 0), y)
equal(u.subs(T, 1), x**2)
equal(v.subs(T, 1), x**3)
K = elimination_kernel([U-x**2, V-x**3], [x], [V, U], [V**2-U**3])
assert all(p.subs({U:0, V:0}) == 0 for p in
           [K[0], S.diff(K[0], U), S.diff(K[0], V)])
print("Obstruction at T=1: kernel", K, "lies in (U,V)^2")

# Two-sided rational inverse. Its denominators specialize to nonzero
# rational functions for every scalar T != 1, including T=0.
li = V/(d+T*U)
xi = U/(d+T*li)
yi = (li-T*xi)/d
equal(li.subs({U:u,V:v}, simultaneous=True), L)
equal(xi.subs({U:u,V:v}, simultaneous=True), x)
equal(yi.subs({U:u,V:v}, simultaneous=True), y)
equal(d*yi+T*xi, li)
equal(xi*(d+T*li), U)
equal(li*(d+T*U), V)

# Mixed-factor repairs unlock this chart. Certify the reverse inclusions
# for their residue kernels by rational points over Q(T). In both cases
# the proposed quotient of Q[T,U,V] is Q[T,T^-1].
m = (T-1)/T
P1 = {x: 1, y: ((m-d)/T-T)/d}
P2 = {x: 1, y: (m-T)/d}
equal(u.subs(P1), m)
equal(v.subs(P1), 0)
equal(b.subs(P1), 0)
equal(u.subs(P2), 0)
equal(L.subs(P2), m)
equal(a.subs(P2), 0)
equal(v/b, L)
equal(u/a, x)
equal(x + (L-x)/d, y)
for (u0,v0), expected in zip([(u,v), (u,L), (x,L), (x,y)],
                              [d*a*b, d*a, d, 1]):
    equal(jac(u0,v0), expected)
print("Repair kernels in order: (1-T+T*U,V), (1-T+T*V,U), (1-T,V-U)")
print("Jacobians: d*a*b, d*a, d, 1. Generic chart is birational, not a polynomial automorphism.")
```
