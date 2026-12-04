```python
import sympy as S

# Enlarge the quadratic-observable test: allow an arbitrary orbit-dependent
# center AND amplitude, with unrestricted phase and canonical conjugate.
# Write u=s/s0, y=2z/sqrt(2s0), h=1-L/M, beta=2bs0/M,
# lam=mu^2*(2s0)/4. Then u*h_uu+h_yy=lam*(1-h-beta*u).
# Suppose u=A(c)+B(c)*cos(theta) on h=c, theta uniform orbital time.
# Twist gives A^2-B^2=(1-c)^2 by averaging 1/u. Constant period and
# Hamilton's equations give h_y^2=g*D with a CONSTANT g>0.
u,c,U,g,lam,beta = S.symbols("u c U g lam beta", real=True)
a,p,q,r = S.symbols("a p q r", real=True)  # A,A',A'',A''' at c
e=1-c
D=2*u*a-u**2-e**2
F=g*(u*p+e)                       # h_yy from differentiating h_y^2
G=(lam-g)*e/u-lam*beta-g*p         # h_uu from the PDE
def dc(expr):
    return S.diff(expr,c)+p*S.diff(expr,a)+q*S.diff(expr,p)+r*S.diff(expr,q)

# Compatibility (h_yy)_uu=(h_uu)_yy, where U=h_u.
lhs=S.diff(F,u,2)+2*dc(S.diff(F,u))*U+dc(dc(F))*U**2+dc(F)*G
rhs=dc(dc(G))*g*D+dc(G)*F
compat=r*(u*U**2+g*D)+q*(2*U+lam*(e-beta*u))+lam*(beta+p)
assert S.factor(lhs-rhs-g*compat)==0

# On any regular arc use (u,c) as coordinates. At fixed c the derivative
# of U is G-U*(D_u+D_c*U)/(2D), by differentiating h_y^2=gD.
# If r != 0, compatibility gives this quadratic P=0, with m=q/r and
# n=lam*(beta+p)/r. Test tangency to P=0 at fixed c, keeping m,n free.
m,n=S.symbols("m n")
P=u*U**2+2*m*U+g*D+m*lam*(e-beta*u)+n
T=S.cancel(u*(D*S.diff(P,u)+S.diff(P,U)*
              (D*G-U*(a-u+(u*p+e)*U))))
disc=S.Poly(S.discriminant(P,U),u)
rem=S.Poly(S.rem(T,P,U),U)
constant=S.Poly(S.cancel(rem.nth(0)*u**2),u)
print("discriminant degree and leading coefficient:",disc.degree(),disc.LC())
print("cleared tangency remainder constant term: degree and leading coefficient:",
      constant.degree(),constant.LC())
assert (disc.degree(),disc.LC())==(3,4*g)
assert constant.LC()==3*g
# For fixed c, odd discriminant degree makes P irreducible over R(u).
# A nonconstant u-interval on the orbit gives a common root of P,T
# throughout that interval, forcing divisibility. Nonzero remainder rules
# this out for EVERY specialization with g>0. Thus A''' vanishes.

# A''=q constant nonzero would make h_u a function of u alone.
p0=S.symbols("p0")
U0=S.solve(compat.subs({r:0,p:p0+q*c}),U)[0]
assert S.diff(U0,c)==0
# Then (h_yy)_u=0. Differentiating this again in y gives g*q*h_y=0.
assert S.factor(S.diff((S.diff(F,u)+dc(F)*U0).subs(p,p0+q*c),c))==g*q
print("quadratic A with nonzero A'' excluded; affine A requires A'=-beta")

# A(0)=1, so A=1-beta*c. W=1-beta*u-h satisfies W_yy=-gW and
# W_uu=-(lam-g)W/u. Its cosine and sine amplitudes solve the latter
# linear ODE. Their sum of squares Q=W^2+h_y^2/g must therefore solve
# Q'''+4V Q'+2V'Q=0, V=(lam-g)/u.
Q=S.factor(((1-beta*u-c)**2+D).subs(a,1-beta*c))
V=(lam-g)/u
ob=S.factor(u**2*(S.diff(Q,u,3)+4*V*S.diff(Q,u)+2*S.diff(V,u)*Q))
print("squared amplitude:",Q,"; ODE obstruction:",ob)
assert S.expand(Q-(2*(1-beta)*u+(beta**2-1)*u**2))==0
assert S.factor(ob-(lam-g)*(4*u*S.diff(Q,u)-2*Q))==0
# If lam!=g, no nonzero polynomial Q solves 2uQ'=Q. If lam=g, both
# amplitudes are affine in u. Q's zero constant term forces both their
# intercepts to vanish, hence Q has zero linear term and beta=1. But
# at the center Hess(h) then has trace lam*(1-beta)=0, impossible for a
# definite Hessian. This excludes the whole single-orbital-harmonic class,
# not observables with higher time harmonics.
```
