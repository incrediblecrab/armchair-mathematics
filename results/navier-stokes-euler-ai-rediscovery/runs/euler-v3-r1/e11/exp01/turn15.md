```python
# Localize the fixed-T prefix estimate in material labels. First enclose the
# required launch moments for the smoothed datum. Use dμ=dr/r dΩ/(4π) on
# each occupied collar, NOT spatial volume: this is the measure in the
# absolute pressure-Hessian estimate at the origin.
import numpy as np
import sympy as S
from fractions import Fraction as F
from math import comb

N,M=512,128
r=S.symbols("r")
eps=F(1,2**512)
def dn(v): return np.nextafter(np.asarray(v,dtype=float),-np.inf)
def up(v): return np.nextafter(np.asarray(v,dtype=float),np.inf)
class I:
    def __init__(self,l,h=None): self.l,self.h=dn(l),up(l if h is None else h)
    def __add__(a,b):
        b=iv(b); return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+-iv(b)
    def __rsub__(a,b): return iv(b)+-a
    def __mul__(a,b):
        b=iv(b)
        s,t,u,v=a.l*b.l,a.h*b.l,a.l*b.h,a.h*b.h
        return I(np.minimum(np.minimum(s,t),np.minimum(u,v)),
                 np.maximum(np.maximum(s,t),np.maximum(u,v)))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=iv(b); assert np.all(b.l>0)
        return a*I(1/b.h,1/b.l)
    def sq(a):
        return I(np.where((a.l<=0)&(a.h>=0),0,np.minimum(a.l*a.l,a.h*a.h)),
                 np.maximum(a.l*a.l,a.h*a.h))
    def sqrt(a): return I(np.sqrt(np.maximum(0,a.l)),np.sqrt(np.maximum(0,a.h)))
    def ab(a): return I(0,np.maximum(abs(a.l),abs(a.h)))
def iv(v): return v if isinstance(v,I) else I(v)

D=lambda g:S.expand(r*S.diff(g,r))
fc=(2-r)**4*(1+18*(r-1)+157*(r-1)**2+888*(r-1)**3)/r**13
fm=r**13*(r-1)**6*(2-r)**6
for v in [-12,-8,1]: fm=D(fm)+v*fm
psi=r**4*(r-1)**4*(2-r)**4
rr=I(1+np.arange(N)[:,None]/N,1+(1+np.arange(N)[:,None])/N)
def radial(g,den,core,num):
    result=[]
    for j in range(num):
        p=S.Poly(S.cancel(g*r**den),r).shift(1); n=p.degree()
        v=I([[float(sum(p.nth(k)*S.Rational(comb(i,k),comb(n,k)) for k in range(i+1)))
              for i in range(n+1)]])
        while len(v.l)<N:
            levels=[v]
            for k in range(n):
                y=levels[-1]
                levels.append((I(y.l[:,:-1],y.h[:,:-1])+I(y.l[:,1:],y.h[:,1:]))*0.5)
            def split(side):
                a=np.stack([getattr(z,side)[:,0] for z in levels],axis=1)
                b=np.stack([getattr(z,side)[:,-1] for z in reversed(levels)],axis=1)
                return np.stack((a,b),axis=1).reshape(-1,n+1)
            v=I(split("l"),split("h"))
        z=I(v.l.min(axis=1)[:,None],v.h.max(axis=1)[:,None])
        for k in range(den): z=z/rr
        inside=I(1/(1+eps),1) if core else I(0)
        a=np.minimum(z.l[:,0],np.r_[inside.l,z.l[:-1,0]])
        b=np.maximum(z.h[:,0],np.r_[inside.h,z.h[:-1,0]])
        a[-1]=min(0,a[-1]); b[-1]=max(0,b[-1])
        result.append(I(1,1+eps)*I(a[:,None],b[:,None]))
        g=D(g)
    return result
C=radial(fc,13,True,3); B=radial(fm,0,False,3); W=radial(psi,0,False,2)
amps=[I(-F(260023,20000000),-F(650057,50000000)),
      I(F(4651799,100000000),F(23259,500000)),
      I(-F(2079621,20000000),-F(1299763,12500000))]
d=I(-F(18095741817,10000),-F(9047865997,5000))
e=I(F(27144189781,5000),F(5428840903,1000))

# Exact sums of pointwise integer roofs and rational cell measures. The
# final radial cell extends to 2*(1+eps); no cell of a vacuum gap is
# incorrectly assigned to a support. North/south reflection halves the grid.
def moment_roof(v):
    a=np.broadcast_to(np.maximum(0,v.h),(N,M))
    rows=np.ceil(a).astype(np.int64)
    val=sum(F(sum(map(int,row)), M*(N+i)) for i,row in enumerate(rows))
    val+=2*eps*sum(map(int,rows[-1]))/M
    return -(-val.numerator//val.denominator)

x=I(np.arange(M)/M,(1+np.arange(M))/M)
w=1-x.sq(); P=(3*x.sq()-1)*0.5
print("R : integrals of |A|, |A|², |A|³, |q|, |q| |u_mer|/r; sup |u_mer|/r")
for i,R in enumerate([1,3,9,27,64]):
    f,df,ddf=C if i==0 else ([z*amps[i-1] for z in B] if i<4 else [I(0)]*3)
    if i==0: c,dc,cx=f,df,I(0)
    elif i<4: c,dc,cx=[I(0)]*3
    else: c,dc,cx=W[0]*(d+x.sq()*e),W[1]*(d+x.sq()*e),2*W[0]*x*e
    # In the orthonormal (r,theta,phi) basis r*A is
    # [[a, sin(theta)*b,-sin(theta)*c],[sin(theta)*h,j,k],[sin(theta)*dc,m,n]].
    a=df*P; b=-x*(2*f-0.5*df); h=-x*(df+0.5*ddf)
    j=f*P+(1-2*x.sq())*(f+0.5*df)
    k=-x*c; m=x*c-w*cx; n=f*P-x.sq()*(f+0.5*df)
    rad=rr*R
    q=(a.sq()+j.sq()+n.sq()+2*(w*(b*h-c*dc)+k*m))/(rad*rad)
    A2=(a.sq()+j.sq()+n.sq()+k.sq()+m.sq()+w*(b.sq()+h.sq()+c.sq()+dc.sq()))/(rad*rad)
    A=A2.sqrt()
    v=((f*P).sq()+w*((f+df*0.5)*x).sq()).sqrt()/rad
    # u_mer=0 identically on the toroidal shell, not just small.
    print(R, [moment_roof(y) for y in [A,A2,A*A2,q.ab()]],
          moment_roof(q.ab()*v) if i<4 else 0,
          int(np.ceil(v.h.max())) if i<4 else 0)
```
