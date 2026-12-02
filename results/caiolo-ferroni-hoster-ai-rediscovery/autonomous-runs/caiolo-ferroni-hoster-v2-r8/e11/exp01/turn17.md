```python
from fractions import Fraction as F
from functools import cache
from math import comb

S = 1 << 80
N, K = 22, 48
slack = 1 << 16

class I:
    __slots__ = ("l","h")
    def __init__(self,l,h): self.l,self.h=l,h
    def __add__(a,b): return I(a.l+b.l,a.h+b.h)
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return I(a.l-b.h,a.h-b.l)
    def __mul__(a,b):
        t=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h)
        return I(min(t)//S,-((-max(t))//S))
    def ab(a): return max(-a.l,a.h)

def iv(v):
    x=F(v)*S
    return I(x.__floor__(),x.__ceil__())
def ball(v,r): return I(v.l-r,v.h+r)
Z,O=iv(0),iv(1)
def cheb(x,n):
    h=[Z,O] if isinstance(x,I) else [0.,1.]
    for _ in range(n): h.append(x*h[-1]-h[-2])
    return h

@cache
def pars(q,interval):
    u=F(1,q)
    a,c=[0]*3,[0]*3
    for m in range(3,N+4):
        a.append(-u**(m-1)/(1-u**m))
        c.append(u**(2*m-4)/((1-u**(m-1))*(1-u**m)))
    b=[1,8,8]
    for m in range(3,N+3):
        b.append(abs(a[m])*8*b[-1]+c[m]*40*b[-2])
    assert b[N+1]<F(1,2**90) and b[N+2]<F(1,4*2**90)
    assert 8*abs(a[N+3])/4+40*c[N+3]<F(1,16)
    f=iv if interval else float
    return f(1-u),f((1-u)*(1-u*u)),f(u),list(map(f,a)),list(map(f,c))

def residual(q,Y,W,H,der=False):
    interval=isinstance(Y,I)
    z,o=(Z,O) if interval else (0.,1.)
    e,f,u,A,C=pars(q,interval)
    v=e*Y
    w=f*W-u*v*v
    b,by,bw=[o,-Y,W],[z,-o,z],[z,z,o]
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
    if der: return o+sm(by,2),sm(bw,2),sm(by,1),o+sm(bw,1)
    return Y-H[2]+sm(b,2),W-o+sm(b,1)

def newton(q,x,Y,W):
    h=cheb(x,N)
    for _ in range(25):
        f,g=residual(q,Y,W,h)
        a,b,c,d=residual(q,Y,W,h,True)
        det=a*d-b*c
        if max(abs(f),abs(g))<2e-14: break
        Y-=(d*f-b*g)/det
        W-=(-c*f+a*g)/det
    return Y,W,(d/det,-b/det,-c/det,a/det)

@cache
def seeds(q):
    y,w=0.,1.
    v=[]
    for j in range(129):
        y,w,_=newton(q,j/64,y,w)
        v.append((y,w))
    return v

@cache
def center(q,x):
    y,w,M=newton(q,float(x),*seeds(q)[round(64*x)])
    cv=lambda v:iv(F(round(v*2**40),2**40))
    return cv(y),cv(w),tuple(map(cv,M))

def chart(q,x,dx,R):
    y,w,M=center(q,x)
    Y,W=ball(y,R),ball(w,R)
    if max(Y.ab(),W.ab())>7*S: return
    H0=cheb(iv(x),K+1)
    H=[I(max(-i*S,h.l-comb(i+1,3)*dx),min(i*S,h.h+comb(i+1,3)*dx))
       for i,h in enumerate(H0)]
    a,b,c,d=residual(q,Y,W,H,True)
    f,g=residual(q,y,w,H)
    A,B,C,D=M
    k=max((O-A*a-B*c).ab()+(A*b+B*d).ab(),
          (C*a+D*c).ab()+(O-C*b-D*d).ab())
    if k>=S: return
    yr=(A*f+B*g).ab()+(k*R+S-1)//S
    wr=(C*f+D*g).ab()+(k*R+S-1)//S
    if max(yr,wr)>=R: return
    return ball(y,yr),ball(w,wr),k,H

@cache
def end(q,x):
    v=chart(q,x,0,S>>24)
    assert v is not None,("endpoint",q,x)
    return v[:2]

@cache
def ncoeff(q):
    u=F(1,q)
    return [iv((1-u)*u**i/(1-u**(i+1))) for i in range(N+1)]

def ceildiv(a,b): return -((-a)//b)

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

    D=[O]+[ball(sum((b[m]*H[m-i-1] for m in range(i+2,N+1)),Z),slack)
            for i in range(1,N)]
    num=[v*w for v,w in zip(ncoeff(q),b)]
    # For i>=N, |D_i| <= 2^-64 * 4^(-(i-N)); same for N_i at i>N.
    Dabs=[v.ab() for v in D]
    dt=sum(Dabs[1:])+2*slack
    dp=sum(i*t for i,t in enumerate(Dabs[1:],1))+(2*N+2)*slack
    if dt>=S: return
    for i in range(N,K): D.append(ball(Z,ceildiv(slack,4**(i-N))))
    for i in range(N+1,K): num.append(ball(Z,ceildiv(slack,4**(i-N))))
    c=[O]
    for n in range(1,K):
        c.append(num[n]-sum((D[i]*c[n-i] for i in range(1,n+1)),Z))

    # Tail norm and first moment of C=N/D beyond k=K. Bound the
    # residual N-D*C_{<K} first, then divide by D in the l1 norm.
    E0=E1=slack
    for j in range(K):
        start=K-j
        t0=sum(Dabs[start:])+ceildiv(2*slack,4**max(0,start-N))
        t1=sum((i-start)*Dabs[i] for i in range(start,N))
        t1+=ceildiv((2*max(0,N-start)+2)*slack,4**max(0,start-N))
        E0+=ceildiv(c[j].ab()*t0,S)
        E1+=ceildiv(c[j].ab()*t1,S)
    M0=ceildiv(E0*S,S-dt)
    M1=ceildiv(E1*S+dp*M0,S-dt)
    half=iv(F(1,2))
    co=[O]+[half*(H[i+1]-H[i-1]) for i in range(1,K)]
    co=[I(max(-S,t.l),min(S,t.h)) for t in co]
    amp=ball(sum((co[i]*c[i] for i in range(K)),Z),M0)
    if amp.l<=0: return
    phase=ball(sum((H[i]*c[i] for i in range(1,K)),Z),K*M0+M1)
    B=F(phase.ab(),amp.l)
    bp=F(max(0,phase.h),amp.l)
    def err(n):
        return F(sum((i-n)*c[i].ab() for i in range(n+1,K))
                 +max(0,K-n)*M0+M1,amp.l)
    # d<=32 is already covered; q=2 has also passed through d=100.
    dmin=65 if q==2 else 33
    eta,small,top=map(err,(1,dmin//2,dmin))
    lam=F(1,128)
    if top>=lam or lam**2*(1+B**2)>=1: return
    # For each i, at least one of the two tail errors (i,d-i) is small.
    margin=(1-lam**2-max(2*(bp+lam),B/4)-4*B*lam
            -(2+4*max(B,lam))*(eta+small)-4*eta*small)
    if margin<=0: return
    return k,weight.l,dt,margin,top

def cover(q):
    stats=[0,0,S,0,0,F(1),F(0)]
    def rec(m,h):
        x=F(2*m+1,1<<(h+1))
        dx=S>>(h+1)
        v=trycell(q,x,dx)
        if v is None:
            if h>=17: raise ArithmeticError(("uncertified cell",q,x,h))
            rec(2*m,h+1)
            rec(2*m+1,h+1)
        else:
            k,w,t,g,p=v
            stats[:]=[stats[0]+1,max(stats[1],k),min(stats[2],w),
                      max(stats[3],t),max(stats[4],h),min(stats[5],g),max(stats[6],p)]
    rec(0,-1)
    n,k,w,t,h,g,p=stats
    assert end(q,F(2))[0].l>0
    assert center(q,F(0))[0].l==center(q,F(0))[0].h==0
    up=lambda v:F(ceildiv((v*10000).numerator,(v*10000).denominator),10000)
    down=lambda v:F((v*10000).__floor__(),10000)
    print("q",q,"ALL-RANK prefix certificate with finite low ranks;",
          "cells,depth,contraction<=,w>=,Dtail<=,margin>=,top error<=:",
          n,h,up(F(k,S)),down(F(w,S)),up(F(t,S)),down(g),up(p),flush=True)

for q in (9,8,7,5,4,3,2): cover(q)
```
