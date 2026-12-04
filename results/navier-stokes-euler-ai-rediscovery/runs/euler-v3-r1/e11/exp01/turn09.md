```python
# A full-space Lagrangian step in a tensor W^(1,p) algebra. Bound the
# Frobenius norms of the first two spatial derivatives, without summing
# 27 separately maximized component norms or differentiating the mollifier.
import numpy as np
import sympy as S
from fractions import Fraction as F
from math import comb

r = S.symbols("r")
N, M = 256, 128
eps = F(1,2**512)
dn = lambda x: np.nextafter(x,-np.inf)
up = lambda x: np.nextafter(x,np.inf)
class I:
    def __init__(self,a,b=None):
        self.l=dn(np.asarray(a,dtype=float))
        self.h=up(np.asarray(a if b is None else b,dtype=float))
    def __add__(a,b):
        b=iv(b)
        return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+-iv(b)
    def __rsub__(a,b): return iv(b)+-a
    def __mul__(a,b):
        b=iv(b)
        p,q,u,v=a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h
        return I(np.minimum(np.minimum(p,q),np.minimum(u,v)),
                 np.maximum(np.maximum(p,q),np.maximum(u,v)))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=iv(b)
        assert np.all(b.l>0)
        return a*I(1/b.h,1/b.l)
    def mag(a): return I(0,np.maximum(abs(a.l),abs(a.h)))
    def sq(a): return I(0,up(a.mag().h*a.mag().h))
    def sqrt(a): return I(0,np.sqrt(np.maximum(0,a.h)))
def iv(z): return z if isinstance(z,I) else I(z)

D=lambda g:S.expand(r*S.diff(g,r))
fc=(2-r)**4*(1+18*(r-1)+157*(r-1)**2+888*(r-1)**3)/r**13
fm=r**13*(r-1)**6*(2-r)**6
for k in [-12,-8,1]: fm=D(fm)+k*fm
psi=r**4*(r-1)**4*(2-r)**4
rr=I(1+np.arange(N)[:,None]/N,1+(1+np.arange(N))[:,None]/N)
def radial(g,den,order):
    boxes=[]
    for _ in range(order+1):
        p=S.Poly(S.cancel(g*r**den),r).shift(1)
        n=p.degree()
        v=I([[float(sum(p.nth(j)*S.Rational(comb(i,j),comb(n,j)) for j in range(i+1)))
              for i in range(n+1)]])
        while v.l.shape[0]<N:
            levels=[v]
            for j in range(n):
                y=levels[-1]
                levels.append((I(y.l[:,:-1],y.h[:,:-1])+I(y.l[:,1:],y.h[:,1:]))*0.5)
            def split(side):
                a=np.stack([getattr(z,side)[:,0] for z in levels],axis=1)
                b=np.stack([getattr(z,side)[:,-1] for z in reversed(levels)],axis=1)
                return np.stack((a,b),axis=1).reshape(-1,n+1)
            v=I(split("l"),split("h"))
        z=I(v.l.min(axis=1)[:,None],v.h.max(axis=1)[:,None])
        for j in range(den): z=z/rr
        boxes.append(z)
        g=D(g)
    return boxes
C=radial(fc,13,3)
B=radial(fm,0,3)
W=radial(psi,0,2)

x=I(np.arange(M)/M,(1+np.arange(M))/M)
w=1-x*x
zero=I(0)
amps=[I(-F(260023,20000000),-F(650057,50000000)),
      I(F(4651799,100000000),F(23259,500000)),
      I(-F(2079621,20000000),-F(1299763,12500000))]
d=I(-F(18095741817,10000),-F(9047865997,5000))
e=I(F(27144189781,5000),F(5428840903,1000))

# u=g*n + h*e_z + k*(e_z cross n), n=x/|x|. For a scalar g(r,mu)
# write m=e_z-mu*n. Then r*grad g=n*Dg+m*g_mu. In the orthonormal
# radial, meridional, azimuthal basis the dimensionless Hessian entries
# are D²g-Dg, sqrt(w)*(Dg_mu-g_mu), Dg-mu*g_mu+w*g_mumu, Dg-mu*g_mu.
def jets(P):  # P[j]=coefficients of 1,mu,mu² for D^j g
    g,gd,gdd=[a+b*x+c*x*x for a,b,c in P]
    gx,gdx=[b+2*c*x for a,b,c in P[:2]]
    gxx=2*P[0][2]
    m=(gd.sq()+w*gx.sq()).sqrt()
    n=((gdd-gd).sq()+2*w*(gdx-gx).sq()+(gd-x*gx+w*gxx).sq()+
       (gd-x*gx).sq()).sqrt()
    return g.mag(),m,n

ps=[4,6,8,12]
acc={p:[F(88*2**p,21),F(0)] for p in ps} # affine ball: |Du|_F=sqrt(7/2)<2
for i,R in enumerate([1,3,9,27,64]):
    f=C if i==0 else ([amp*amps[i-1] for amp in B] if i<4 else [zero]*4)
    k=[(f[j],0,0) if i==0 else ((0,0,0) if i<4 else (W[j]*d,0,W[j]*e))
       for j in range(3)]
    g=[(-f[j]*0.5,0,(f[j]-f[j+1])*0.5) for j in range(3)]
    h=[(0,f[j]+f[j+1]*0.5,0) for j in range(3)]
    u,u1,u2=jets(g)
    _,v1,v2=jets(h)
    z,z1,z2=jets(k)
    # |r*Dn|_F=sqrt(2), |r²*D²n|_F=sqrt(6); the cross product
    # with e_z is contractive. No singular angular denominators.
    rt2,rt6=I(2).sqrt(),I(6).sqrt()
    grad=(u1+rt2*u+v1+w.sqrt()*z1+rt2*z)/(rr*R)
    hess=(u2+2*rt2*u1+rt6*u+v2+w.sqrt()*z2+2*rt2*z1+rt6*z)/(rr*rr*R*R)
    # Round up pointwise before quadrature: only integer powers and exact
    # rational cell volumes (using pi<22/7) enter the final p-norm.
    roofs=[np.ceil(k.h).astype(np.int64).tolist() for k in [grad,hess]]
    print("R",R,"tensor sup roofs",*[max(map(max,V)) for V in roofs])
    for p in ps:
        for j,V in enumerate(roofs):
            A=sum(((N+a+1)**3-(N+a)**3)*sum(z**p for z in row)
                  for a,row in enumerate(V))
            acc[p][j]+=F(88*R**3*A,21*M*N**3)

# For each support separately, averaging dilations with amplitude <=lambda
# costs at most (1+eps)^3 in the pth powers for either derivative. After
# smoothing the supports still do not intersect, so their pth powers add.
def ceilroot(q,p):
    z=int(S.integer_nthroot(q.numerator//q.denominator,p)[0])
    return z if z**p>=q else z+1
assert (1+eps)**3<F(1001,1000)
best=None
for p,riesz in zip(ps,[F(5,2),F(15,4),F(81,16),F(123,16)]):
    # Hilbert-tensor algebra norm A=2*(ell^(-3/p)||F||p +
    # 2*ell^(1-3/p)||DF||p). Ball averaging + FTC bounds ||F||inf<=A/2:
    # V^(-1/p)<1 and (4pi)^(-1/p)*((p-1)/(p-3))^(1-1/p)<2.
    # This applies to every bilinear contraction of norm <=1 by Leibniz.
    G,H=[ceilroot(q*F(1001,1000),p) for q in acc[p]]
    L,c=min((2*(G/c**3+2*c**(p-3)*H),c) for c in [F(i,128) for i in range(1,1025)])
    L=-(-L.numerator//L.denominator)
    # Each R_i costs <=cot(pi/(2p))<riesz (rotations of the Hilbert
    # transform; Hilbert-valued bound follows by Gaussian scalarization).
    # Stacking three R_i costs sqrt(3)*riesz, by Minkowski in L^(p/2).
    # Hence div reconstruction costs 3*riesz²; curl costs 3sqrt(3)*riesz².
    # Polarized e2 has norm <=1: B -> tr(B)*I-B^T has Frobenius norm
    # as an operator equal to 2. Cauchy curl is a row-cross contraction
    # of norm <=1; m/(m+n) averages to 1/2 in the scalar convolution.
    # Polarized determinant is an average of six row triple products.
    a,b=F(45,8)*riesz**2,3*riesz**2
    Y=1/(2*a+1)
    rad=(Y-a*Y**2-b*Y**3)/L
    assert L*rad+a*Y**2+b*Y**3==Y
    # Round to inverse-integer time, always down.
    inv=-(-rad.denominator//rad.numerator)
    print("p,G,H,c,A1, certified series radius >=",p,G,H,c,L,"1/"+str(inv))
    if best is None or inv<best[0]: best=inv,Y,p
inv,Y,p=best
rho=F(1,inv)
t=rho/2
# At half radius, coefficient positivity gives summed tail after degree 4
# <= Y/64 for the single axial entry. Include the full-space quartic.
print("half-step",t,"signed-loss upper <",
      S.ceiling(10**8*(81591414*t**4+t**5/(1-t)+Y/64))/10**8)
# Quantitative sign window, conditional on the reported jet calibration.
# The same fifth-order Cauchy tail is <= (Y/2)*(s/rho)^5 throughout.
pos=min(t,F(76512766)*rho**5/Y)
power=0
while F(1,10**power)>pos: power+=1
print("for 0<s<=10^-"+str(power)+", signed loss >= 38256383*s^4, p =",p)
```
