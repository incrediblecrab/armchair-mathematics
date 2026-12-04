```python
import sympy as s

# Continue the reflected star from k=3, using t=1/k.  Allow an arbitrary
# displacement along the equality side, rather than guessing its size at k>3.
t, a, T = s.symbols('t a T', positive=True)
k = 1/t
z = (1+t)/(1-t)
r = k*z
h = 2*(k-1)/(k**2+1)
V = s.Matrix
H,L,M,N = [h*V(q) for q in [(1,r),(k,-z),(-r,-1),(z,-k)]]
lam = s.diag(1,r)
F = s.factor
def zero(x):
    return all(F(e)==0 for e in x)

# T parametrizes the contact side: L is T=0, the missing hub is T=1.
line = L+T*(H-L)
y = F(s.solve(line[1],T)[0])
bmax = F(s.solve(line[0],T)[0])
b = 1+a*(bmax-1)
Y = line.subs(T,y).applyfunc(F)
D = line.subs(T,b).applyfunc(F)
# If the polygon endpoint extends beyond T=bmax, use its u=0 crossing
# instead, i.e. a=1; this is also a dictionary site.
p0=s.Rational(1,4)
jL,jM,jN = [F(p0*x[0]/(x[0]-H[0])) for x in (L,M,N)]
assert all(zero(j*(x-H)-p0*lam*x) for x,j in zip((L,M,N),(jL,jM,jN)))
assert zero(sum((x for x in (H,L,M,N)),s.zeros(2,1)))
assert zero(sum((p0*x*x.T for x in (H,L,M,N)),s.zeros(2))-2*s.eye(2))
assert zero(D.subs({t:s.Rational(1,3),a:s.Rational(1,9)})-V([16,116])/45)

# Interpolate H between Y and D to preserve the loads at M and N.
wY,wD = F((b-1)/(b-y)),F((1-y)/(b-y))
pY,pD = F(p0*wY/y),F(p0*wD/b)
pL = F(2*p0-pY-pD)
X=[L,Y,D,M,N]
p=[pL,pY,pD,p0,p0]
J={(0,2):F(4*pL*jL/b),
   (1,2):F(wY*(-jM*M[1]-jN*N[1])/D[1]),
   (1,3):F(wY*jM),(1,4):F(wY*jN),
   (2,3):F(wD*jM),(2,4):F(wD*jN)}
force=[-pi*lam*x for pi,x in zip(p,X)]
for (i,j),q in J.items():
    f=q*(X[i]-X[j])
    force[i]+=f
    force[j]-=f
assert all(zero(f) for f in force) and F(sum(p)-1)==0
assert zero(sum((pi*x*x.T for pi,x in zip(p,X)),s.zeros(2))-2*s.eye(2))

u,v=s.symbols('u v')
g1,g2=2*z-z**2*u-v,2*z+u+z**2*v
prod=s.Poly(g1*g2,u,v)
assert F(prod.coeff_monomial(u**2)+z**2)==F(prod.coeff_monomial(v**2)+z**2)==0
assert F(prod.coeff_monomial(1)-4*z**2)==0

# Exact signs for 0<t<=1/3, 0<a<=1. Substitution maps this rectangle
# (apart from t=0 and a=0) onto independent nonnegative variables.
q,c=s.symbols('q c',nonnegative=True)
def nonnegative(expr):
    n,d=F(expr.subs({t:1/(3+q),a:1/(1+c)})).as_numer_denom()
    if n==0: return True
    P,Q=s.Poly(n,q,c),s.Poly(d,q,c)
    if Q.coeff_monomial(1)<0: P,Q=-P,-Q
    return min(P.coeffs())>=0 and min(Q.coeffs())>=0 and Q.coeff_monomial(1)>0
assert all(nonnegative(f) for f in [y,1-y,b-1,bmax-b,*p,*J.values()])
for x in [L,D,M,N]:
    assert all(nonnegative(g.subs({u:x[0],v:x[1]})) for g in (g1,g2))
print('rho, axis roots y,bmax, effective endpoint b:',[F(i) for i in (r,y,bmax,b)])
print('Y,D:',tuple(Y),tuple(D))
print('interpolation weights:',wY,wD)
print('general masses:',p)
print('general cables:',J)
print('k=3 masses:',[F(e.subs({t:s.Rational(1,3),a:s.Rational(1,9)})) for e in p])
print('large-rate signs verified on 0<t<=1/3 and 0<a<=1.')
print('Along a=t^2, leading terms at t=0:')
for name,e in zip(['pL','pY','pD','pM','pN',*map(str,J)],p+list(J.values())):
    print(name,F(e.subs(a,t**2)).as_leading_term(t))
```
