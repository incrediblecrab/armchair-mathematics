```python
import sympy as S

r, z, y, A, M = S.symbols("r z y A M", real=True)
Q = S.Rational
def zero(e):
    assert S.factor(S.cancel(S.expand(e))) == 0, e

def fg(k, z, r):
    if k == 1:
        return ((3-r)*z+2*r-3)/2, ((1-r)*z+2*r-1)/2
    return ((3*r-1)*z+1-2*r)/2, (3*(r-1)*z+3-2*r)/2

def D(k, z, y, r):
    f, g = fg(k,z,r)
    return S.expand(2*(y*f-z*g))

def X(k,z):
    return S.Matrix([z-1,k*z-2])

# Symbolic checks for arbitrary invariant rail boxes. M is mass on rail 1.
m, n = 1+3*A, 1-A
def affine_mean(poly, first, mass):
    a,b = S.Poly(poly,z).all_coeffs()
    return a*first+b*mass

f,g = fg(1,z,r)
F,G = fg(3,z,r)
for k,ff,gg,j in [(1,f,g,3),(3,F,G,1)]:
    for e in ff*S.Matrix([1,k])-gg*S.Matrix([1,j])-S.diag(1,r)*X(k,z):
        zero(e)
# Equality of stJ marginals and zero total tangential residual per rail.
zero(affine_mean(g,m,1)-affine_mean(G,n,1))
zero(affine_mean(f,Q(1,2),M)-affine_mean(G,Q(1,2),1-M))
zero(affine_mean(F,Q(1,2),1-M)-affine_mean(g,Q(1,2),M))
zero((3-m)/2 + (Q(5,3)-n)/Q(2,3)-2)

# At a singleton hub y, the opposite residual is p D(z,y)/(2y).
# E_mu[D(z,y)/z]=0 for any correct mean and reciprocal mean.
for k,mean,axis,expected in [
    (1,4-3*y,(1,2),(r*(y-1),3*y-2)),
    (3,(4-y)/3,(Q(2,3),1),((y-2)/3,r*(y-1)))
]:
    P = S.Poly(D(k,z,y,r),z)
    a,b,d = P.all_coeffs()
    zero(a*mean+b+d*(2-1/y))
    for t,e in zip(axis,expected):
        zero(P.eval(t)-e)
print("Universal rail equilibrium, secant, and singleton-trimming identities verified.")

# Exact stress test: the extremal envelope cuts one rail at a root from
# a NON-vertex opposite tangency. Check that cut against all four hubs,
# and test the actual face endpoint, rather than declaring a separation.
rr = S.Integer(16)
E = tuple(map(Q,("1/8","41/24","3/8","13/12")))
l0,h0,L0,H = E
L = Q(29,45)
zero(fg(3,L,rr)[1])
def two_roots(poly):
    a,b,c = S.Poly(poly,z).all_coeffs()
    assert a>0 and b*b-4*a*c>0
    return tuple(S.factor((-b+sg*S.sqrt(b*b-4*a*c))/(2*a)) for sg in (-1,1))
l, l2 = two_roots(D(1,z,L,rr))
h, h2 = two_roots(D(1,z,H,rr))
assert l0 < l < 1 < h < h0 < h2
assert L0 < L < Q(2,3) < 1 < H
# At any occupied upper s-extreme D(1,s,H)>=0, hence s<=h.
# At any occupied lower s-extreme D(1,s,L)<=0, hence s>=l.
hubs = [X(1,l0),X(1,h0),X(3,L0),X(3,H)]
Lam = S.diag(1,rr)
def K(xx,hub):
    return S.factor(S.Matrix.hstack(xx-hub,Lam*xx).det())
cut = X(1,l)
assert cut[0]!=0 and cut[1]!=0 and fg(1,l,rr)[1]!=0
for hub in hubs:
    assert S.simplify(K(cut,hub)).is_zero is False
zero(K(X(1,h),hubs[-1]))
amax = S.factor((h-1)/3)
ab = (amax,S.factor(1-3*amax))
sites = [X(1,h),X(3,L),X(3,H)]
mat = S.Matrix([[1,1,1], [x[0] for x in sites], [x[1] for x in sites]])
p = [S.radsimp(v) for v in mat.inv()*S.Matrix([1,0,0])]
J = {(0,2):p[0]*fg(1,h,rr)[1]/H, (1,2):p[1]*fg(3,L,rr)[0]/(L-H)}
assert all(S.simplify(v)>0 for v in [*p,*J.values()])
for i,x in enumerate(sites):
    residual = -p[i]*Lam*x
    for (a,b),v in J.items():
        if a==i: residual += v*(x-sites[b])
        if b==i: residual += v*(x-sites[a])
    for e in residual: zero(e)
for j in range(2):
    zero(sum(v*x[j]**2 for v,x in zip(p,sites))-ab[j])
# The other endpoint is the vertical two-site component.
for i,x in enumerate([X(1,Q(1)),X(3,Q(1))]):
    opposite = X(3 if i==0 else 1,Q(1))
    for e in rr*(x-opposite)/4-Lam*x/2: zero(e)
print("E,r:", E,rr)
print("non-dictionary lower cut:",l,"; minimum polynomial:",S.minimal_polynomial(l,z))
print("attained maximum: s =",h,"; (A,B) =",ab)
print("verified: full face interval = dictionary face interval = [0,Amax]")
```
