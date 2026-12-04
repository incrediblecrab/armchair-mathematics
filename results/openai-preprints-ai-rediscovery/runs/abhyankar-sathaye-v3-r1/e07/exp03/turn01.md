```python
import sympy as S

x, y, z, s, b = S.symbols("x y z s b")
W, X, Y, Z, t = S.symbols("W X Y Z t")
a = S.Matrix(3, 3, S.symbols("a11 a12 a13 a21 a22 a23 a31 a32 a33"))
v = S.Matrix([x, y, z])
V = [X, Y, Z]

def graph(F):
    return [F] + list(v * S.Matrix([F]).jacobian(v))

def homog(f):
    p = S.Poly(f, x, y, z)
    if p.is_zero:
        return S.Integer(0)
    return sum(c * W**(p.total_degree()-sum(m)) *
               S.prod(q**e for q, e in zip(V, m)) for m, c in p.terms())

def graph_equations(F):
    return [homog(q-g) for q, g in zip([t]+list(a), graph(F))]

def boundary_arc(F, xyz, denom):
    sub = dict(zip(v, xyz))
    projective = [denom] + [S.cancel(denom*u) for u in xyz]
    affine = [S.cancel(g.subs(sub, simultaneous=True)) for g in graph(F)]
    # Polynomial extension over s=0 puts the endpoint in the actual graph
    # closure, not just the zero set before saturation by W.
    assert all(S.denom(u).free_symbols.isdisjoint({s}) for u in projective+affine)
    endpoint = [u.subs(s, 0) for u in projective+affine]
    assert endpoint[0] == 0 and endpoint[4:] == [0]*10
    return endpoint[:4]

# For emptiness it suffices to use equations already in the saturated ideal.
lin = graph_equations(z)
assert all(S.expand(lin[1+3*i+2] - (W*a[i, 2]-V[i])) == 0 for i in range(3))
print("F=z: W=0 forces X=Y=Z=0; empty projective boundary.")

F = x+x**2*y
eq = graph_equations(F)
assert S.expand(eq[2] - (W**3*a[0, 1]-X**3)) == 0
print("F=x+x²y: W=0 forces X=0.")
print("Endpoints covering Y≠0:", boundary_arc(F, [s, -1/(2*s), b/s], s))
print("Endpoint with Y=0:", boundary_arc(F, [s**2, -1/(2*s**2), 1/s**3], s**3))
print("Thus the reduced boundary above (t,a)=(0,0) is exactly the line W=X=0.")
```
