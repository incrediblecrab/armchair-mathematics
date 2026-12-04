```python
import sympy as S

# k=A*u, l=B*v, d=k-l. Use the orthonormal transverse basis
# (z, (d/r) cross z) at the difference mode.
A,B,r = S.symbols("A B r", positive=True)
c,t = S.symbols("c t", real=True)  # cos(theta), sin(theta)
u,v,z = S.Matrix([1,0,0]),S.Matrix([c,t,0]),S.Matrix([0,0,1])
d = A*u-B*v
e = d.cross(z)/r
for s in [-1,1]:
    for j in [-1,1]:
        a,h = s*A,j*B
        X = (z+S.I*s*u.cross(z)).cross(z-S.I*j*v.cross(z))
        Q = s*j*t
        assert S.simplify(X.dot(z)-Q) == 0
        assert S.simplify(X.dot(e)-S.I*Q*(a+h)/r) == 0
        # i*d cross maps z -> i*r*e and e -> -i*r*z.
        H = S.factor(2*(a+h)/(1+(a+h)**2/r**2))
        q = S.factor((A*(H-h)+B*(a-H))/(a-h))
        positive_form = (2*r**2*(A+B)/(r**2+(A+B)**2) if s==j else
            (2*A*B+2*r**2*(A-B)**2/(r**2+(A-B)**2))/(A+B))
        assert S.factor(q-positive_form) == 0
        print((s,j), "positive effective weight:",positive_form)

R = S.Rational
leak = [R(148,25),R(107892,1825),R(28672,325)]
q = [R(175,37),R(1553,333),R(131,28)]
print("D'' =",sum(leak))
print("retained critical full-minus-truncated curvature =",
      -2*sum(w*n for w,n in zip(q,leak)))
```
