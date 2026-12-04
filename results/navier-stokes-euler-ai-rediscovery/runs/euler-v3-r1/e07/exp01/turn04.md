```python
import sympy as s

# Isolate the part of p_zz,t that a thin exterior meridional shell can change
# while keeping the affine core, initial p_zz, and kinetic energy fixed.
f,h,k,j,F,H,J = s.symbols("f h k j F H J", real=True)
def D(v):
    return s.expand(sum(y*v.diff(x) for x,y in [(f,h),(h,k),(k,j),(F,H),(H,J)]))
def L(v):
    return D(D(v))+5*D(v)-14*v

S=(60*f*h-6*f*j-18*f*k+10*h**2+2*h*k)/7
W=2*f+16*h/15+2*k/15
adj=D(D(f))-5*D(f)-14*f
assert s.expand(W-s.Rational(2,15)*(adj+13*h+29*f))==0
assert s.expand(F*adj-f*L(F)-D(F*h-f*H-5*f*F))==0

primitive=(-6*f**2*k+7*f*h**2-18*f**2*h+20*f**3)/7
assert s.expand(f*S-D(primitive)+h**3-46*f*h**2/7)==0
remainder=S-L(-6*f*h/7)
assert s.expand(7*remainder-D(10*h**2+12*f*h)-28*h**2+24*f*h)==0
print("Exact l=4 cross integral:")
print("int W F = (2/15)[-20*a^3/7 - int h^3 + (46/7)int f*h^2 + int (13h+29f)*F]")
print("7F = -6fh + G'*(10h^2+12fh) + G*(28h^2-24fh), stars are convolutions")

# Thus int W F + (2/15)int h^3 stays bounded if ||f||_inf, ||h||_1,
# ||h||_2 stay bounded: the convolution terms are bounded in both L^1 and
# L^inf. In particular this estimate does not need ||h||_inf.
x=s.symbols("x",real=True)
Gl=-s.exp(2*x)/9
Gr=-s.exp(-7*x)/9
assert Gl.subs(x,0)==Gr.subs(x,0)
assert (Gr.diff(x)-Gl.diff(x)).subs(x,0)==1
for n in (0,1):
    norm=s.integrate(abs(s.diff(Gl,x,n)),(x,-s.oo,0))+s.integrate(abs(s.diff(Gr,x,n)),(x,0,s.oo))
    print("Green kernel L1, derivative order",n,":",norm)

# Angular average of |u_meridional|²/R² in the shell.
m=s.symbols("m")
P=s.legendre(2,m)
density=s.integrate((f*P)**2+(1-m*m)*((3*f+h)*P.diff(m)/6)**2,(m,-1,1))/2
assert s.expand(density-f**2/5-(3*f+h)**2/30)==0
print("Shell energy = 4*pi*int exp(5x)[f^2/5+(3f+h)^2/30]dx")

# In x=log R, beyond both base cutoffs, add f_shell = ±A_d psi((x-x0)/d).
# Choose psi' to consist of eta(y) and -(1/2)eta((y-2)/2), disjoint,
# eta nonnegative, smooth, nonzero, supported in (0,1). Its integral is zero,
# so psi is compactly supported. Its cubic slope moment is positive.
print("int psi'^3 / int eta^3 =",1+2*(-s.Rational(1,2))**3)
# Normalize the shell energy to 1 exactly. The density above gives A_d/sqrt(d)
# tending to a positive constant, hence int h_shell^3 grows as ±const/sqrt(d).
# All other terms in p_zz,t are bounded (g is unchanged, off the shell).
# At b²=45a²/28 this tests opposite actual short-prefix work signs on the
# respective Euler evolutions, despite matched energy and p_zz(0,0)=0.
```
