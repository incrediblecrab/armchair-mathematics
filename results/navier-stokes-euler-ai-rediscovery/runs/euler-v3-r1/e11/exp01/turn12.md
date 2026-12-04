```python
# Data for restarting the Lagrangian estimate with the material equation for
# A=Du: dA/dt = -dev(A²) + the nonlocal Hessian applied to tr(A²).
# In particular, enclose the actual pressure source rather than replacing
# it by |A|² at launch. All norms are for the full smoothed datum.
import numpy as np
import sympy as S
from math import comb, isqrt
from fractions import Fraction as F

N,M=512,128
r=S.symbols("r")
eps=F(1,2**512)
class I:
    def __init__(self,l,h=None):
        self.l=np.nextafter(np.asarray(l,dtype=float),-np.inf)
        self.h=np.nextafter(np.asarray(l if h is None else h,dtype=float),np.inf)
    def __add__(a,b):
        if isinstance(b,J): return NotImplemented
        b=iv(b); return I(a.l+b.l,a.h+b.h)
    __radd__=__add__
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return a+-b
    def __rsub__(a,b): return -a+b
    def __mul__(a,b):
        if isinstance(b,J): return NotImplemented
        b=iv(b)
        s,t,u,v=a.l*b.l,a.h*b.l,a.l*b.h,a.h*b.h
        return I(np.minimum(np.minimum(s,t),np.minimum(u,v)),np.maximum(np.maximum(s,t),np.maximum(u,v)))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=iv(b); assert np.all(b.l>0)
        return a*I(1/b.h,1/b.l)
    def sq(a):
        return I(np.where((a.l<=0)&(a.h>=0),0,np.minimum(a.l*a.l,a.h*a.h)),
                 np.maximum(a.l*a.l,a.h*a.h))
    def sqrt(a): return I(np.sqrt(np.maximum(0,a.l)),np.sqrt(np.maximum(0,a.h)))
    def mag(a): return np.maximum(abs(a.l),abs(a.h))
def iv(v): return v if isinstance(v,I) else I(v)
class J: # interval jet: value, log-radius derivative, mu derivative
    def __init__(self,v,h=0,k=0): self.v,self.h,self.k=iv(v),iv(h),iv(k)
    def __neg__(a): return J(-a.v,-a.h,-a.k)
    def __add__(a,b):
        b=jet(b); return J(a.v+b.v,a.h+b.h,a.k+b.k)
    __radd__=__add__
    def __sub__(a,b): return a+-jet(b)
    def __rsub__(a,b): return -a+b
    def __mul__(a,b):
        b=jet(b); return J(a.v*b.v,a.h*b.v+a.v*b.h,a.k*b.v+a.v*b.k)
    __rmul__=__mul__
    def sq(a): return J(a.v.sq(),2*a.v*a.h,2*a.v*a.k)
def jet(a): return a if isinstance(a,J) else J(a)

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
        # r/lambda can land in the preceding cell; cap the two endpoints
        # by also taking the adjacent affine or zero extension.
        inside=I(1/(1+eps),1) if core else I(0)
        a=np.minimum(z.l[:,0],np.r_[inside.l,z.l[:-1,0]])
        b=np.maximum(z.h[:,0],np.r_[inside.h,z.h[:-1,0]])
        a[-1]=min(0,a[-1]); b[-1]=max(0,b[-1])
        result.append(I(1,1+eps)*I(a[:,None],b[:,None]))
        g=D(g)
    return result
C=radial(fc,13,True,4)
B=radial(fm,0,False,4)
W=radial(psi,0,False,3)
amps=[I(-F(260023,20000000),-F(650057,50000000)),
      I(F(4651799,100000000),F(23259,500000)),
      I(-F(2079621,20000000),-F(1299763,12500000))]
d=I(-F(18095741817,10000),-F(9047865997,5000))
e=I(F(27144189781,5000),F(5428840903,1000))

x=J(I(np.arange(M)/M,(1+np.arange(M))/M),0,1)
w=1-x.sq(); sn=w.v.sqrt(); P=(3*x.sq()-1)*0.5
names=["|A|_F","strain_op","|tr A²|","|grad tr A²|","|dev A²|_F"]
sup=[2,1,1,0,3]
mass=[F(88*z*z,21) for z in sup]
for i,R in enumerate([1,3,9,27,64]):
    Fm=C if i==0 else ([z*amps[i-1] for z in B] if i<4 else [I(0)]*4)
    f,df,ddf=[J(a,b) for a,b in zip(Fm,Fm[1:])]
    if i==0: c,dc,cx=f,df,J(0)
    elif i<4: c,dc,cx=[J(0)]*3
    else:
        z,dz=J(W[0],W[1]),J(W[1],W[2])
        c,dc,cx=z*(d+x.sq()*e),dz*(d+x.sq()*e),2*z*x*e
    # r*A in the moving spherical frame. Entries 01,10,02,20 below
    # have a common sin(theta) factored out until after taking the trace.
    a=df*P
    b=-x*(2*f-0.5*df)
    h=-x*(df+0.5*ddf)
    j=f*P+(1-2*x.sq())*(f+0.5*df)
    k=-x*c
    m=x*c-w*cx
    n=f*P-x.sq()*(f+0.5*df)
    q=a.sq()+j.sq()+n.sq()+2*(w*(b*h-c*dc)+k*m)
    A=[[a.v,b.v*sn,-c.v*sn],[h.v*sn,j.v,k.v],[dc.v*sn,m.v,n.v]]
    norm=lambda mat:sum(z.sq() for row in mat for z in row).sqrt()
    sy=[[(A[h][l]+A[l][h])*0.5 for l in range(3)] for h in range(3)]
    dev=[[sum(A[h][t]*A[t][l] for t in range(3))-(q.v/3 if h==l else 0)
          for l in range(3)] for h in range(3)]
    rad=rr*R
    vals=[norm(A)/rad,(I(2)/3).sqrt()*norm(sy)/rad,q.v/(rad*rad),
          ((q.h-2*q.v).sq()+w.v*q.k.sq()).sqrt()/(rad*rad*rad),norm(dev)/(rad*rad)]
    roofs=[np.ceil(z.mag()).astype(np.int64) for z in vals]
    bounds=[int(np.max(z)) for z in roofs]
    print("R",R,dict(zip(names,bounds)))
    sup=list(map(max,sup,bounds))
    for j,Z in enumerate(roofs):
        # The enlarged last cell contains the smoothed edge: multiplying
        # all volumes by (1+2^-40) more than covers this extension.
        nz=sum(((N+a+1)**3-(N+a)**3)*sum(int(v)**2 for v in row)
               for a,row in enumerate(Z))
        mass[j]+=F(88*R**3*nz,21*N**3*M)*(1+F(1,2**40))
def sqrtceil(z):
    a=isqrt(z.numerator//z.denominator)
    return a if a*a==z else a+1
print("whole-space sup roofs",dict(zip(names,sup)))
print("whole-space L² roofs",dict(zip(names,map(sqrtceil,mass))))
```
