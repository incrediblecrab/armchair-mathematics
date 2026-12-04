```python
import sympy as S

# For sources supported away from 0, the change in canonical p_zz(0)
# is obtained by integrating (u_i u_j) against D_zzij (1/(4*pi*r)).
x, y, z = X = S.symbols("x y z", real=True)
N = 1/S.sqrt(x*x+y*y+z*z)  # omit 1/(4*pi)
H = S.hessian(S.diff(N,z,2), X)
P = {x:1,y:0,z:0}
M = S.Matrix([[-S.Rational(1,2),-1,0],[1,-S.Rational(1,2),0],[0,0,1]])
B = (M*S.Matrix(X)).cross(S.Matrix(X))/3
print("4*pi D_zzij N at e1:", H.subs(P).tolist())
for k in (S.eye(3)[:,0], S.eye(3)[:,1]):
    b = k.cross(B.subs(P))
    print("k, k cross B, shell sign coefficient:",
          list(k), list(b), (b.T*H.subs(P)*b)[0])

# Independent shell-kernel check for the radial cutoff. Write
# u/(A*r) = h*a + d*b with a=M*n, b=a-(n.a)n, d=r*h'/3.
# T = 4*pi*r^5 * D_zzij N. Average over the sphere by axial symmetry.
s,c = S.symbols("s c", real=True)
n = S.Matrix([s,0,c])
ez = S.eye(3)[:,2]
a = M*n
b = a - (n.dot(a))*n
T = (105*c**2*n*n.T
     -15*(n*n.T + 2*c*(ez*n.T+n*ez.T) + c**2*S.eye(3))
     +3*(S.eye(3)+2*ez*ez.T))
def avg(p):
    p = S.rem(S.expand(p),s*s+c*c-1,s)
    assert s not in p.free_symbols
    return S.integrate(p,(c,-1,1))/2
print("angular shell coefficients of h^2, h*d, d^2:",
      [avg((a.T*T*a)[0]), 2*avg((a.T*T*b)[0]), avg((b.T*T*b)[0])])
```
