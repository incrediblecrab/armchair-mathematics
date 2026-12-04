```python
import sympy as s

# Absorb the strain/swirl amplitudes in f,g: f(0)=a, g(0)=b in physical radius.
# D=d/d(log R); h=Df, k=D²f, j=D³f, l=Dg.
m,f,h,k,j,g,l,a,b,I = s.symbols("m f h k j g l a b I", real=True)
q=1-m*m
P2,P4=[s.legendre(n,m) for n in (2,4)]
def avg(v):
    return s.expand(s.integrate(s.expand(v),(m,-1,1))/2)

# R*(omega_theta/r)=m*Q. D_t(omega_theta/r)=r^-4 * partial_z(Gamma²).
Q=-(5*h+k)/2
DQ=-(5*k+j)/2
B=(3*f+h)*s.diff(P2,m)/6
Rq_t=s.expand(-f*P2*m*(DQ-Q)-q*B*Q+2*m*g*l)
T4=Rq_t.coeff(m,3)/s.diff(P4,m).expand().coeff(m,3)
T2=s.factor((Rq_t-T4*s.diff(P4,m))/s.diff(P2,m))
assert s.expand(Rq_t-T2*s.diff(P2,m)-T4*s.diff(P4,m))==0

# (D²+5D) f2_t=-6*T2. Integrate over dlogR to recover the axial strain rate.
weights={f*h:-a**2/2,f*k:-I,f*j:0,h*h:I,h*k:0,g*l:-b**2/2}
def integ(v):
    total=0
    for powers,c in s.Poly(v,f,h,k,j,g,l).terms():
        total+=c*weights[s.prod(x**n for x,n in zip((f,h,k,j,g,l),powers))]
    return s.expand(total)
adot=integ(6*T2/5)
print("a_t =",adot)
p0=s.expand(-adot-a*a)
print("pzz =",p0)

# The l=4 meridional acceleration F solves (D-2)(D+7)F=S.
S=s.expand(-20*T4)
print("l=4 forcing =",S)
# For f=a*phi(log(R)/L), phi a smooth plateau cutoff across [0,1],
# choose Fapp to cancel the sole O(1/L) forcing; the residual is O(1/L²)
# on a log interval of length L. The decaying inverse has L¹ norm 1/14.
def D(v):
    return s.expand(h*s.diff(v,f)+k*s.diff(v,h)+j*s.diff(v,k))
Fapp=-s.expand(S).coeff(h,1).coeff(f,1)*f*h/14
res=s.expand(S-(D(D(Fapp))+5*D(Fapp)-14*Fapp))
print("Fapp =",Fapp,"; residual =",res)
assert res.subs({k:0,j:0}).expand().coeff(h,1)==0

# Time derivative of the azimuthal speed divided by cylindrical radius.
gt=(f+m*m*h)*g-f*P2*l
sw=avg(2*(3-15*m*m)*q*g*gt)
print("swirl velocity-kernel shell =",sw)
# For g=b*phi with f=a*phi, int h*g²=int f*g*l=-a*b²/3.
swfar=s.expand(sw.subs({h*g**2:-a*b**2/3,f*g*l:-a*b**2/3},simultaneous=True))
assert not swfar.has(f,h,g,l)

# pzz_t: l=2 poloidal term by polarization of -9*a²/14;
# swirl distribution term by differentiating 2*b²/5, b_t=a*b;
# l=4 term int F*(2f+16h/15+2k/15) from turn 2. Its limit as L→∞
# is int 2*f*Fapp, since ||F-Fapp||_1=O(1/L).
cross=s.expand(2*f*Fapp).coeff(f,2).coeff(h)*(-a**3/3)
p1=s.expand(-s.Rational(9,7)*a*adot+s.Rational(4,5)*a*b**2+swfar+cross)
print("lim pzz_t =",p1)
critical=s.solve(p0,b**2)[0]
print("at pzz=0: b² =",critical,", lim pzz_t =",s.factor(p1.subs(b**2,critical)))
# Positive pzz_t at pzz=0 would make J'^2-J'(0)^2 strictly negative
# on short positive prefixes. A small reduction of b then gives pzz<0
# initially but still negative work at one fixed prefix by continuous dependence.
```
