```python
from fractions import Fraction as F
from functools import cache
from math import comb

# Certify the pole charts for the seven remaining field orders. All enclosures
# use integer endpoints divided by 2^80. Floats propose chart centers only.
S=1<<80
class I:
    __slots__=("l","h")
    def __init__(self,l,h): self.l,self.h=l,h
    def __add__(a,b): return I(a.l+b.l,a.h+b.h)
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return I(a.l-b.h,a.h-b.l)
    def __mul__(a,b):
        v=(a.l*b.l,a.h*b.h,a.l*b.h,a.h*b.l)
        return I(min(v)//S,-((-max(v))//S))
    def ab(a): return max(-a.l,a.h)
def iv(v):
    v=F(v)*S
    return I(v.__floor__(),v.__ceil__())
def ball(v,r): return I(v.l-r,v.h+r)
Z,O=iv(0),iv(1)
N=22
slack=1<<16  # 2^-64, including infinite tails; rounding is separate.
def cheb(x,n):
    h=[x-x,x-x+1] if not isinstance(x,I) else [Z,O]
    for _ in range(n): h.append(x*h[-1]-h[-2])
    return h
def chbox(x,rad):
    H=cheb(x,N+1)
    return [I(max(-i*S,h.l-comb(i+1,3)*rad),min(i*S,h.h+comb(i+1,3)*rad))
            for i,h in enumerate(H)]
@cache
def constants(q):
    u=F(1,q)
    a=[0]*3
    c=[0]*3
    for m in range(3,N+4):
        a.append(-u**(m-1)/(1-u**m))
        c.append(u**(2*m-4)/((1-u**(m-1))*(1-u**m)))
    # On complex |Y|, |W|<=8, |v|<=8 and |w|<=40.
    b=[1,8,8]
    for m in range(3,N+3):
        b.append(abs(a[m])*8*b[-1]+c[m]*40*b[-2])
    assert b[N+1]<F(1,2**90) and b[N+2]<F(1,4*2**90)
    assert 8*abs(a[N+3])/4+40*c[N+3]<F(1,16)
    return u,a,c
def params(q,interval):
    u,a,c=constants(q)
    f=iv if interval else float
    return f(1-u),f((1-u)*(1-u*u)),f(u),list(map(f,a)),list(map(f,c))
@cache
def pars(q,i): return params(q,i)

def residual(q,Y,W,H,der=False):
    interval=isinstance(Y,I)
    z,o=(Z,O) if interval else (0.,1.)
    e,f,u,A,C=pars(q,interval)
    v=e*Y
    w=f*W-u*v*v
    b=[o,-Y,W]
    by=[z,-o,z]
    bw=[z,z,o]
    wy=-(u+u)*v*e
    for m in range(3,N+1):
        a,c=A[m]*v,C[m]*w
        if der:
            by.append(a*by[-1]+c*by[-2]+A[m]*e*b[-1]+C[m]*wy*b[-2])
            bw.append(a*bw[-1]+c*bw[-2]+C[m]*f*b[-2])
        b.append(a*b[-1]+c*b[-2])
    def sm(b,k):
        v=sum((b[m]*H[m-k] for m in range(3,N+1)),z)
        return ball(v,slack) if interval else v
    if der: return (o+sm(by,2),sm(bw,2),sm(by,1),o+sm(bw,1))
    return (Y-H[2]+sm(b,2),W-o+sm(b,1))

@cache
def center(q,x):
    xx=float(x)
    h=cheb(xx,N)
    Y,W=xx,1.
    for j in range(30):
        f,g=residual(q,Y,W,h)
        if max(abs(f),abs(g))<1e-14: break
        a,b,c,d=residual(q,Y,W,h,True)
        det=a*d-b*c
        Y-=(d*f-b*g)/det
        W-=(-c*f+a*g)/det
    a,b,c,d=residual(q,Y,W,h,True)
    det=a*d-b*c
    cv=lambda v:iv(F(round(v*2**40),2**40))
    return cv(Y),cv(W),tuple(map(cv,(d/det,-b/det,-c/det,a/det)))

def chart(q,x,dx,R):
    y,w,M=center(q,x)
    Y,W=ball(y,R),ball(w,R)
    assert max(Y.ab(),W.ab())<=7*S
    h=chbox(iv(x),dx)
    a,b,c,d=residual(q,Y,W,h,True)
    f,g=residual(q,y,w,h)
    A,B,C,D=M
    k=max((O-A*a-B*c).ab()+(A*b+B*d).ab(),
          (C*a+D*c).ab()+(O-C*b-D*d).ab())
    if k>=S: return
    yr=(A*f+B*g).ab()+(k*R+S-1)//S
    wr=(C*f+D*g).ab()+(k*R+S-1)//S
    if max(yr,wr)>=R: return
    return ball(y,yr),ball(w,wr),k,h
@cache
def end(q,x):
    v=chart(q,x,0,S>>24)
    assert v is not None,("endpoint",q,x)
    return v[:2]

def trycell(q,x,dx):
    R=8*dx
    out=chart(q,x,dx,R)
    if out is None: return
    Y,W,k,H=out
    y,w,_=center(q,x)
    for t in (x-F(dx,S),x+F(dx,S)):
        yy,ww=end(q,t)
        if (yy-y).ab()>R or (ww-w).ab()>R: return
    e,f,u,A,C=pars(q,True)
    v=e*Y
    weight=f*W-u*v*v
    if weight.l<=0: return
    b=[O,-Y,W]
    for m in range(3,N+1): b.append(A[m]*v*b[-1]+C[m]*weight*b[-2])
    Ds=[O]+[ball(sum((b[m]*H[m-i-1] for m in range(i+2,N+1)),Z),slack)
            for i in range(1,N)]
    # For i>=N, D_i uses m>=i+2 so |D_i|<2^-87*4^(-(i-N)).
    Dt=sum(v.ab() for v in Ds[1:])+slack
    if Dt>=S: return
    return k,weight.l,Dt

def cover(q):
    stats=[0,0,S,0,0]
    def rec(m,h):
        x=F(2*m+1,1<<(h+1))
        dx=S>>(h+1)
        v=trycell(q,x,dx)
        if v is None:
            assert h<18,(q,m,h)
            rec(2*m,h+1)
            rec(2*m+1,h+1)
        else:
            k,w,t=v
            stats[:]=[stats[0]+1,max(stats[1],k),min(stats[2],w),
                      max(stats[3],t),max(stats[4],h)]
    rec(0,-1)
    n,k,w,t,h=stats
    up=lambda v:F((v*10000+S-1)//S,10000)
    print("q",q,"certified continuous pole chart x in [0,2];",
          "leaves,max depth,max contraction,min w,max ||D-1||:",
          n,h,up(k),F(w*10000//S,10000),up(t),flush=True)

for q in (2,3,4,5,7,8,9): cover(q)
```
