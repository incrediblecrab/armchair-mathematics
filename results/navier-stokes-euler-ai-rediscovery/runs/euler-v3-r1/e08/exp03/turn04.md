```python
import sympy as s
m,r,u=s.symbols('m r u', real=True)
avg=lambda f:s.integrate(s.expand(f),(m,-1,1))/2
P,Q=s.legendre(2,m),s.legendre(4,m)
dot=lambda f,g:(1-m**2)*s.diff(f,m)*s.diff(g,m)
L=-s.Rational(31,98)
# Same annular pressure localization, probing the degree-four angular
# component: an affine core requires this pressure component to vanish.
# h=d^2 P4(z/r)/(4 pi r^5), phi=curl(chi*x cross grad h)/4.
# F=phi-grad h on the shell. Normalize d=1. F=0 at the outer edge,
# F=-grad h at the inner edge. Both boundary fluxes in shell Euler vanish:
# p is quadratic, and the meridional tangential velocity is grad_S P2/2.
print("inner momentum and pressure boundary pairings:",
      avg(-5*P**2*Q+P*dot(P,Q)/2),avg(Q),avg(P*Q))
# For V*=grad((r²-32/r³)*P2/98), evaluate int V*V*:DF using
# div(V*V*)=grad(|V*|²/2). V*_r=P2 and V*_tan=L grad_S P2 at r=1.
sstar=avg(-5*P**2*Q + L*P*dot(P,Q) + 5*Q*(P**2+L**2*dot(P,P))/2)
print("quartic-mode benchmark stress:",sstar)
assert sstar == -s.Rational(6400,16807)
assert avg(P*Q)==avg(dot(P,Q))==0  # B(V*)=0 for ANY strain history

chi=10*u**3-15*u**4+6*u**5
CB2=s.factor(s.integrate(s.diff(chi,u)**2/(1+u)**8,(u,0,1))
             *avg(Q**2+dot(Q,Q)/16)/(4*s.pi))
# Bounds for sym DF in an orthonormal polar frame: |P4|<=1,
# |grad_S P4|<=45/16, ||Hess_S P4||<=10 by its cosine expansion
# and |m P4'(m)|<=10. |chi'|<=15/8, |chi''|<=6.
cp=s.Rational(15,8)
rr=30+5*cp
rt=(6+s.Rational(5,4)*cp+s.Rational(6,8))*s.Rational(45,16)
tt=5+10*(1+cp/4)
CD=(max(rr,tt)+rt)/(4*s.pi)
print("shell norm constants CB² and CD:",CB2,CD)

# On *any* completed doubling with a(t)=J'/J and fixed affine ball:
# sigma X <= CB ||eta'||_2 Y + CD(2 sqrt(K X max eta) Y + max eta Y²),
# X=int_0^1 eta (T a)^2 du, Y²=T/d^5 int_leg ||v-a V*_d||² dt.
# Pick an endpoint-free weight with finite int 1/eta and int eta'^2.
alpha=s.Rational(3,4)
# eta=[4u(1-u)]^alpha; eta'=alpha*4^alpha*[u(1-u)]^(alpha-1)*(1-2u)
G=alpha**2*4**(2*alpha)*s.beta(2*alpha-1,2*alpha-1)/(4*alpha-1)
R=s.beta(1-alpha,1-alpha)/4**alpha
Xmin=s.log(2)**2/R
sigma=-sstar
K=62*s.pi/245
# Divide by X before applying X>=Xmin, to preserve the direction.
lin=s.sqrt(CB2*G/Xmin)+2*CD*s.sqrt(K)
Z=2*sigma/(lin+s.sqrt(lin**2+4*CD*sigma)) # Y/sqrt(X) >= Z
print("universal excess floor, with no affine-in-time ansatz:",
      s.N(Xmin*Z**2,12))
print("total shell budget: kinematic floor and improved floor:",
      s.N(K*s.log(2)**2,12),s.N(K*s.log(2)**2+Xmin*Z**2,12))
```
