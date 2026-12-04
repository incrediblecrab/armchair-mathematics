```python
# Enclose the occupied inner collars' contribution to p_zz,tt(0,0)+12
# for the smoothed calibrated datum. Use the full-space Leray projection
# twice. Angular polynomial projections are exact; radial antiderivatives
# are enclosed even when their integrands change sign.
import numpy as np
import sympy as S
from math import comb
from functools import lru_cache

r,x = S.symbols("r x")
Q = S.Rational
eps = Q(1,2**512)
N = 8192
Rs = [1,3,9,27]

class I:
    def __init__(self,l,h=None):
        self.l=np.nextafter(np.asarray(l,dtype=float),-np.inf)
        self.h=np.nextafter(np.asarray(l if h is None else h,dtype=float),np.inf)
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
        assert np.all((b.l>0)|(b.h<0))
        return a*I(1/b.h,1/b.l)
    def __pow__(a,n):
        if n<0: return I(1)/(a**(-n))
        if n==0: return I(1)
        if n==1: return a
        z=a**(n//2)
        p,q=z.l*z.l,z.h*z.h
        zz=I(np.where((z.l<=0)&(z.h>=0),0,np.minimum(p,q)),np.maximum(p,q))
        return zz*a if n%2 else zz
    def __getitem__(a,k): return I(a.l[k],a.h[k])
def iv(a): return a if isinstance(a,I) else I(a)
def stack(z): return I(np.stack([v.l for v in z]),np.stack([v.h for v in z]))
def bounds(v): return int(np.floor(v.l)),int(np.ceil(v.h))

D=lambda g:S.expand(r*S.diff(g,r))
fc=(2-r)**4*(1+18*(r-1)+157*(r-1)**2+888*(r-1)**3)/r**13
fm=r**13*(r-1)**6*(2-r)**6
for k in [-12,-8,1]: fm=D(fm)+k*fm
amps=[I(1),I(-Q(260023,20000000),-Q(650057,50000000)),
      I(Q(4651799,100000000),Q(23259,500000)),
      I(-Q(2079621,20000000),-Q(1299763,12500000))]
a=1+np.arange(N)/N
b=a+1/N
rr=I(a,b)
def smooth_box(g,den,core):
    # Bernstein subdivision of the numerator on [1,2].
    p=S.Poly(S.cancel(g*r**den),r).shift(1)
    n=p.degree()
    co=I([[float(sum(p.nth(k)*Q(comb(i,k),comb(n,k)) for k in range(i+1)))
           for i in range(n+1)]])
    while len(co.l)<N:
        lev=[co]
        for j in range(n):
            z=lev[-1]
            lev.append((z[:,:-1]+z[:,1:])*0.5)
        def subdiv(h):
            left=np.stack([getattr(v,h)[:,0] for v in lev],axis=1)
            right=np.stack([getattr(v,h)[:,-1] for v in reversed(lev)],axis=1)
            return np.stack((left,right),axis=1).reshape(-1,n+1)
        co=I(subdiv("l"),subdiv("h"))
    box=I(np.min(co.l,axis=1),np.max(co.h,axis=1))/rr**den
    # In a cell, r/lambda can also be in the preceding cell. At the
    # first endpoint the core D^k f is r, and the remote profiles are 0.
    z=I(Q(1)/(1+eps),1) if core else I(0)
    lo=np.minimum(box.l,np.r_[z.l,box.l[:-1]])
    hi=np.maximum(box.h,np.r_[z.h,box.h[:-1]])
    # Extend the last cell through 2(1+eps); include the zero extension.
    lo[-1]=min(0,lo[-1]); hi[-1]=max(0,hi[-1])
    return I(1,1+eps)*I(lo,hi)

F=[]; W=[]
for j in range(4):
    c=smooth_box(fc,13,True)
    m=smooth_box(fm,0,False)
    F.append(stack([c]+[m*v for v in amps[1:]]))
    W.append(stack([c]+[I(np.zeros(N)) for _ in range(3)]))
    fc,fm=D(fc),D(fm)

# Polynomials in x=cos(theta), with interval coefficients.
def add(*v):
    return [sum((p[k] for p in v if k<len(p)),0) for k in range(max(map(len,v)))]
def sc(v,c): return [z*c for z in v]
def mul(p,q):
    return [sum((p[i]*q[k-i] for i in range(len(p)) if 0<=k-i<len(q)),0)
            for k in range(len(p)+len(q)-1)]
def dx(p): return [i*p[i] for i in range(1,len(p))] or [0]
def ev(p,X):
    z=0
    for v in reversed(p): z=z*X+v
    return z
w=[1,0,-1]
def field(f,df,g):
    return [sc([-0.5,0,1.5],f),[0,-f-df*0.5],[g]]
U,DU,DDU=[field(F[k],F[k+1],W[k]) for k in range(3)]
core=field(1,1,1)
def force(U,V,DV):
    a,b,c=U
    f,g,h=V
    df,dg,dh=DV
    return [add(sc(mul(a,df),-1),mul(w,add(mul(b,dx(f)),mul(b,g),mul(c,h)))),
            add(sc(mul(a,dg),-1),sc(mul(b,add([0]+g,sc(mul(w,dx(g)),-1),f)),-1),
                [0]+mul(c,h)),
            add(sc(mul(a,dh),-1),sc(mul(b,add([0]+h,sc(mul(w,dx(h)),-1))),-1),
                sc(mul(c,add(f,[0]+g)),-1))]
def plus(A,B): return [add(p,q) for p,q in zip(A,B)]
G=force(U,U,DU)
DG=plus(force(DU,U,DU),force(U,DU,DDU))
Gc=force(core,core,core)
R=I(np.array(Rs)[:,None])*I(a,b+np.r_[np.zeros(N-1),float(2*eps)])
width=I(np.array(Rs)[:,None])*I(np.full(N,1/N),
                                np.full(N,1/N)+np.r_[np.zeros(N-1),float(2*eps)])
# The last upper endpoints above round to 2 and 1/N, respectively.
# The outward rounding in I encloses the 2*eps extensions.
@lru_cache(None)
def weight(l,k,theta):
    P=S.legendre(l,x)
    v=(1-x*x)*S.diff(P,x) if theta else P
    return (2*l+1)*sum(c/(j+1) for (j,),c in S.Poly(x**k*v,x).terms() if j%2==0)
def proj(p,l,theta):
    return sum((c*I(weight(l,k,theta)) for k,c in enumerate(p) if weight(l,k,theta)),I(0))
@lru_cache(None)
def leg(l):
    return [int(c) if c.is_Integer else I(c)
            for c in reversed(S.Poly(S.legendre(l,x),x).all_coeffs())]
def cumsum_box(v,rev):
    lo,hi=v.l,v.h
    if rev: lo,hi=lo[:,::-1],hi[:,::-1]
    err=(4*N*np.finfo(float).eps)*np.sum(np.maximum(abs(lo),abs(hi)),axis=1)+1e-250
    before=lambda z:np.c_[np.zeros(len(Rs)),np.cumsum(z,axis=1)[:,:-1]]
    partial=I(before(lo)-err[:,None]+np.minimum(0,lo),
              before(hi)+err[:,None]+np.maximum(0,hi))
    total=I(np.sum(lo,axis=1)-err,np.sum(hi,axis=1)+err)
    return (partial[:,::-1] if rev else partial),total

# Inside the outer toroidal shell its harmonic pressure coefficients are
# B2=-123/140 and B4=-Y by calibration. B6 vanishes: angular integration
# pairs P7 with the degree-five derivative of (1-x²)(d+e*x²)^2.
# The second Leray projection has no incident pressure from that shell:
# the quadratic forcing there is purely azimuthal at this order.
Bouter={0:I(0),2:I(-Q(123,140)),4:I(-Q(19099,10000),-Q(9549,5000))}
def project(G,DG,first):
    pr=[0]; ar=[0]; Dar=[0]; prx=[0]; Dprx=[0]
    for l in range(0,(4 if first else 6)+1,2):
        f=proj(G[0],l,False); beta=proj(G[1],l,True)
        m=1 if first else 2
        coreL=(proj(Gc[1],l,True)-l*proj(Gc[0],l,False))*m/(l+3)
        z,t=cumsum_box(width*R**l*(beta-l*f),False)
        pre=[coreL+sum((t[j] for j in range(i)),0) for i in range(4)]
        L=(z+stack(pre)[:,None])*R**(-l-1)
        z,t=cumsum_box(width*R**(-l-1)*(beta+(l+1)*f),True)
        outside=-(2*l+1)*Bouter[l] if first else I(0)
        post=[outside+sum((t[j] for j in range(i+1,4)),0) for i in range(4)]
        H=(z+stack(post)[:,None])*R**l
        p=-(L+H)/(2*l+1)
        v=(-(l+1)*L+l*H)/(2*l+1)
        P=leg(l); Px=dx(P)
        ar=add(ar,sc(P,v)); prx=add(prx,sc(Px,p))
        if first:
            Dar=add(Dar,sc(P,((l+1)**2*L+l*l*H)/(2*l+1)-beta))
            Dprx=add(Dprx,sc(Px,f-v))
    scaled=[ar,add(G[1],prx),G[2]]
    acc=[sc(p,1/R) for p in scaled]
    if not first: return acc
    ds=[Dar,add(DG[1],Dprx),DG[2]]
    return acc,[sc(add(a,sc(b,-1)),1/R) for a,b in zip(ds,scaled)]
A,DA=project(G,DG,True)
B=project(plus(force(A,U,DU),force(U,A,DA)),None,False)

# Subtract 6 u⊗u from the twice differentiated stress; by calibration the
# residual is identically zero on the affine ball. Outside it the kernel
# of the pressure Hessian has no contact term.
ang=I(0)
P12=S.legendre(12,x)
for ((a0,b0),_) in S.polys.polytools.intervals(P12,eps=Q(1,10**24)):
    if b0<=0: continue
    X=I(a0,b0); w=1-X**2; P2=(3*X**2-1)/2
    wx=I(2)/(w*ev(dx(leg(12)),X)**2)
    u,v,z=([ev(p,X) for p in f] for f in [U,A,B])
    def H(f,g):
        a,b,c=f; h,j,k=g
        return 24*P2*a*h+w*(24*X*(a*j+b*h)+2*(3*w-3*X**2-3*P2)*b*j+
                              (3-15*X**2)*c*k)
    ang+=wx*(2*H(v,v)+2*H(u,z)-6*H(u,u))
_,v=cumsum_box(ang*width*R**-3,False)
print("inner residual, by occupied collar:",[bounds(v[i]) for i in range(4)])
# Turn 5 enclosed the *unsubtracted* second pressure derivative of the
# outer collar plus vacuum. The subtraction adds -6*(2*B2) there.
full=sum((v[i] for i in range(4)),I(1809077706,1896560761))-12*Bouter[2]
print("full smoothed p_zz,tt + 12:",bounds(full))
print("full fourth-order axial stretch-loss coefficient:",bounds(full/24))
```
