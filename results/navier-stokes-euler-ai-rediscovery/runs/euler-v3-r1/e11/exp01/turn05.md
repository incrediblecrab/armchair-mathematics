```python
# Full outer-shell part of the fourth-order stretch coefficient.
# This includes the pressure incident from all four inner supports. No
# pressure-rate solve is needed here: u is azimuthal, u_t is meridional,
# and the azimuthal component of grad(p_t) vanishes by axisymmetry.
import numpy as np
import sympy as S
from functools import lru_cache

x, r = S.symbols("x r")
Q = S.Rational
eps = Q(1, 2**512)
N = 32768
dn = lambda a: np.nextafter(a, -np.inf)
up = lambda a: np.nextafter(a, np.inf)

class I:
    def __init__(self, lo, hi=None):
        self.l = dn(np.asarray(lo, dtype=float))
        self.h = up(np.asarray(lo if hi is None else hi, dtype=float))
    def __add__(a,b):
        b = iv(b)
        return I(a.l+b.l, a.h+b.h)
    __radd__ = __add__
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+-iv(b)
    def __rsub__(a,b): return iv(b)+-a
    def __mul__(a,b):
        b = iv(b)
        p,q,u,v = a.l*b.l, a.l*b.h, a.h*b.l, a.h*b.h
        return I(np.minimum(np.minimum(p,q),np.minimum(u,v)),
                 np.maximum(np.maximum(p,q),np.maximum(u,v)))
    __rmul__ = __mul__
    def __truediv__(a,b):
        b = iv(b)
        assert np.all((b.l>0)|(b.h<0))
        return a*I(1/b.h,1/b.l)
    def __pow__(a,n):
        if n<0: return I(1)/(a**(-n))
        if n==0: return I(1)
        if n==1: return a
        z = a**(n//2)
        p,q = z.l*z.l,z.h*z.h
        zz = I(np.where((z.l<=0)&(z.h>=0),0,np.minimum(p,q)),np.maximum(p,q))
        return zz*a if n%2 else zz

def iv(a): return a if isinstance(a,I) else I(a)
def mean(g):
    return sum(c/(i+1) for (i,),c in S.Poly(g,x).terms() if i%2==0)
def peval(f,z):
    a=I(0)
    for c in S.Poly(f,x).all_coeffs(): a=a*z+I(c)
    return a

ls = [0,2,4,6]
P = {l:S.legendre(l,x) for l in ls}
w = 1-x*x
D = lambda g:S.expand(r*S.diff(g,r))
fc = (2-r)**4*(1+18*(r-1)+157*(r-1)**2+888*(r-1)**3)/r**13
fm = r**13*(r-1)**6*(2-r)**6
for c in [-12,-8,1]: fm = D(fm)+c*fm
fc,fm = S.expand(fc),S.expand(fm)
@lru_cache(None)
def collar(l,f,g):
    v=S.Integer(0)
    for t in S.Add.make_args(S.expand(r**l*f*g)):
        a,b=t.as_coeff_exponent(r)
        assert b!=-1
        v+=a*(S.Integer(2)**(b+1)-1)/(b+1)
    return v
@lru_cache(None)
def moment(l,F,G):
    a,_=S.integrate(S.expand(r**l*F[0]*G[0]),r).as_independent(x)
    return a.subs(r,1)-a.subs(r,0)+collar(l,F[1],G[1])
@lru_cache(None)
def gram(l,F,G):
    m=moment(l,F,G)
    err=11*eps*sum(moment(l,Z,Z) for Z in [F,G,tuple(map(D,F)),tuple(map(D,G))])
    return I(m-err,m+err)
amps=[I(1),I(-Q(260023,20000000),-Q(650057,50000000)),
      I(Q(4651799,100000000),Q(23259,500000)),
      I(-Q(2079621,20000000),-Q(1299763,12500000))]
E={}
for l in ls:
    E[l]=I(0)
    if l==0: continue
    p=P[l]
    dp=S.diff(p,x)
    for i,R in enumerate([1,3,9,27]):
        F=(r,fc) if i==0 else (S.Integer(0),fm)
        H=tuple(S.expand((2*g+D(g))/6) for g in F)
        ar=l*(l-1)*p*P[2]**2
        if i==0: ar+=(l*p-x*dp)*w
        az=2*(l-1)*dp*w*P[2]*3*x
        at=(l*p+w*S.diff(dp,x)-x*dp)*w*9*x*x
        M=sum((I(mean(g))*gram(l,U,V) for g,U,V in
               [(ar,F,F),(az,F,H),(at,H,H)] if mean(g)),I(0))
        E[l]+=M*amps[i]**2*I(Q(R,64)**(l+1))

# Dimensionless s=r/64. For Psi the smoothed toroidal radial factor,
# G=d+e*x^2, the source r² Delta p has mode
# alpha_l D(Psi²)+(alpha_l+beta_l)Psi², where alpha projects w*G²
# and beta projects -d_x(w*x*G²). Integrating D(Psi²) by parts in
# the radial Green formula leaves only integrals of Psi².
d=I(-Q(18095741817,10000),-Q(9047865997,5000))
e=I(Q(27144189781,5000),Q(5428840903,1000))
g2=[d**2,2*d*e,e**2]
ds=I((2*(1+eps)-1)/N)
z0=I(1)+I(np.arange(N))*ds
z=I(z0.l,(z0+ds).h)
y=z/I(1,1+eps)
pos=lambda v:I(np.maximum(0,v.l),np.maximum(0,v.h))
psi2=(I(1,1+eps)*y**4*pos(y-1)**4*pos(2-y)**4)**2
roundfac=4*N*np.finfo(float).eps

def partial(v,reverse):
    # Positive integrand: left/right sums include none/all of the
    # current cell. Inflate for at most N binary64 additions.
    a,b=np.maximum(0,v.l),np.maximum(0,v.h)
    if reverse: a,b=a[::-1],b[::-1]
    lo=np.r_[0,np.cumsum(a)[:-1]]*(1-roundfac)-1e-275
    hi=np.cumsum(b)*(1+roundfac)+1e-275
    return I(lo[::-1],hi[::-1]) if reverse else I(lo,hi)

pot={}
acc={}
for l in ls:
    alpha=sum((I((2*l+1)*mean(w*x**(2*k)*P[l]))*v for k,v in enumerate(g2)),I(0))
    beta=sum((I((2*l+1)*mean(w*x**(2*k+1)*S.diff(P[l],x)))*v
              for k,v in enumerate(g2)),I(0))
    left=(beta-l*alpha)*z**(-l-1)*partial(ds*z**l*psi2,False)
    right=(beta+(l+1)*alpha)*z**l*partial(ds*z**(-l-1)*psi2,True)
    inc=E[l]*z**(-l-1)
    pot[l]=inc-(left+right)/(2*l+1)
    acc[l]=(l+1)*inc-((l+1)*left-l*right)/(2*l+1)

# A=r*(u_t)_r, C=r*(u_t)_theta/sin(theta). For W=u_phi,
# (u_tt)_phi= -u_t.grad W - W*(u_t)_cyl/cyl_radius.
# Integrate the W derivative by parts using div(u_t)=0 and W=0 at
# both radial endpoints. If h=(3-15*x²)/r^5 is the azimuthal entry
# of Hess[partial_zz(1/r)], this replaces 2*h*W*(u_tt)_phi by
# W²*(u_t.grad h - 2*h*(u_t)_cyl/cyl_radius) under the integral.
# The resulting angular polynomial has degree <=14. Gauss integration
# is exact; roots are isolated rationally and weights enclosed.
p16=S.legendre(16,x)
ang=I(0)
for ((a,b),_) in S.polys.polytools.intervals(p16,eps=Q(1,10**24)):
    if b<=0: continue
    X=I(a,b)
    W=1-X**2
    weight=I(2)/(W*peval(S.diff(p16,x),X)**2)
    A=sum((acc[l]*peval(P[l],X) for l in ls),I(0))
    C=X*(d+e*X**2)**2*psi2+sum((pot[l]*peval(S.diff(P[l],x),X) for l in ls),I(0))
    U2=W*(d+e*X**2)**2*psi2
    Z=peval(P[2],X)
    H=3-15*X**2
    aa=4*(12*Z*A**2+24*X*W*A*C+W*(3*W-3*X**2-3*Z)*C**2)
    ub=U2*(-7*H*A-(-30*X*W+2*X*H)*C)
    ang+=weight*(aa+ub)

cells=ang*z**-5*ds/I(64**4)
err=roundfac*np.sum(np.maximum(abs(cells.l),abs(cells.h)))+1e-250
outer=I(np.sum(cells.l)-err,np.sum(cells.h)+err)
vac=I(Q(105434221591,1000),Q(105436005477,1000))
def bounds(v): return int(np.floor(v.l)),int(np.ceil(v.h))
print("p_zz,tt contribution of occupied outer collar:",bounds(outer))
print("all vacuum plus occupied outer collar:",bounds(vac+outer))
print("their t^4 stretch-loss coefficient:",bounds((vac+outer)/24))
```
