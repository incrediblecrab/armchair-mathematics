```python
import sympy as s

# R=|x|, m=z/R, D=R*d/dR; h=Df, k=Dh, l=Dg.
# Streamfunction a*r^2*z*f(R)/2 and azimuthal velocity b*r*g(R).
m,a,b,f,h,k,g,l = s.symbols("m a b f h k g l", real=True)
q = 1-m**2
def D(v):
    return h*v.diff(f) + k*v.diff(h) + l*v.diff(g)
def avg(v):
    return s.factor(s.integrate(s.expand(v), (m,-1,1))/2)

U = -a*(f+m**2*h)/2     # u_r/r
W = a*(f+q*h/2)          # u_z/z
B = b*g                   # u_theta/r
Ur = U+q*(D(U)-m*U.diff(m))
Wz = W+m*(m*D(W)+q*W.diff(m))
UzWr = m*q*(m*D(U)+q*U.diff(m))*(D(W)-m*W.diff(m))
source = Ur**2 + U**2 + Wz**2 + 2*UzWr - 2*B*(B+q*D(B))
assert s.expand(Ur+U+Wz)==0
S0 = s.expand(source.subs({f:1,g:1,h:0,k:0,l:0}))
S2 = s.expand(avg((3*m**2-1)*source))
print("Pressure Hessian: local term -tr(A^2)/3 =", -S0/3)
print("PV integrand with measure dR/R =", s.collect(S2,[a**2,b**2]))

# f,g equal one near zero and vanish near infinity. Integrate with
# dR/R=d(log R); I=int h^2 dR/R. Fail explicitly on any unhandled term.
I=s.Symbol("I", nonnegative=True)
weights={f*h:-s.Rational(1,2), f*k:-I, h**2:I, h*k:0, g*l:-s.Rational(1,2)}
def integrate_shell(v):
    total=0
    for powers,c in s.Poly(v,f,h,k,g,l).terms():
        mon=s.prod(x**n for x,n in zip((f,h,k,g,l),powers))
        total+=c*weights[mon]
    return s.expand(total)
print("Full p_zz(0,0) =", s.expand(-S0/3+integrate_shell(S2)))

# Independent exterior formula after integrating both divergences by parts:
# use d_zzij N against u_i*u_j, N=1/(4*pi*R).
vr=q*U+m**2*W           # u dot (x/R), divided by R
vz=m*W                   # u_z/R
vv=q*(U**2+B**2)+vz**2   # |u|^2/R^2
far=avg((105*m**2-15)*vr**2-60*m*vr*vz+(3-15*m**2)*vv+6*vz**2)
print("Velocity-kernel shell integrand =",s.expand(far))
print("Interior/distribution term inferred by subtraction =",
      s.expand(-S0/3+integrate_shell(S2)-integrate_shell(far)))
```
