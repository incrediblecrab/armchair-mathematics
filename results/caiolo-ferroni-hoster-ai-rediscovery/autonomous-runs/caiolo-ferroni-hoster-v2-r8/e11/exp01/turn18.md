```python
from fractions import Fraction as F
from functools import cache
from math import comb

# Binary field: use a parameter box sized from the preconditioned residual,
# rather than imposing the fixed ratio R/dx=8. Certify the same pole branch
# at shared endpoints. The finite binary computation covered d<=100.
S=1<<80
N,K=22,40
slack=1<<16

class I:
    __slots__=("l","h")
    def __init__(self,l,h): self.l,self.h=l,h
    def __add__(a,b): return I(a.l+b.l,a.h+b.h)
    def __neg__(a): return I(-a.h,-a.l)
    def __sub__(a,b): return I(a.l-b.h,a.h-b.l)
    def __mul__(a,b):
        t=(a.l*b.l,a.h*b.h,a.l*b.h,a.h*b.l)
        return I(min(t)//S,-((-max(t))//S))
    def ab(a): return max(-a.l,a.h)

def iv(v):
    x=F(v)*S
    return I(x.__floor__(),x.__ceil__())
def ball(v,r): return I(v.l-r,v.h+r)
def ceildiv(a,b): return -((-a)//b)
Z,O=iv(0),iv(1)
def cheb(x,n):
    h=[Z,O] if isinstance(x,I) else [0.,1.]
    for _ in range(n): h.append(x*h[-1]-h[-2])
    return h

u=F(1,2)
e,f=1-u,(1-u)*(1-u*u)
A,C=[0]*3,[0]*3
for m in range(3,N+4):
    A.append(-u**(m-1)/(1-u**m))
    C.append(u**(2*m-4)/((1-u**(m-1))*(1-u**m)))
bound=[1,8,8]
for m in range(3,N+3):
    bound.append(abs(A[m])*8*bound[-1]+C[m]*40*bound[-2])
assert bound[N+1]<F(1,2**90) and bound[N+2]<F(1,4*2**90)
assert abs(A[N+3])*8/4+C[N+3]*40<F(1,16)
def params(cv):
    return cv(e),cv(f),cv(u),list(map(cv,A)),list(map(cv,C))
pars=[params(float),params(iv)]
numfac=[iv(e*u**i/(1-u**(i+1))) for i in range(N+1)]

def build(Y,W,der=False):
    interval=isinstance(Y,I)
    z,o=(Z,O) if interval else (0.,1.)
    e,f,u,A,C=pars[interval]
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
    return w,b,by,bw

def residual(Y,W,H,der=False):
    inter=isinstance(Y,I)
    z,o=(Z,O) if inter else (0.,1.)
    _,b,by,bw=build(Y,W,der)
    def sm(b,k):
        v=sum((b[m]*H[m-k] for m in range(3,N+1)),z)
        return ball(v,slack) if inter else v
    if der: return o+sm(by,2),sm(bw,2),sm(by,1),o+sm(bw,1)
    return Y-H[2]+sm(b,2),W-o+sm(b,1)

def newton(x,Y,W):
    h=cheb(x,N)
    for _ in range(32):
        f,g=residual(Y,W,h)
        a,b,c,d=residual(Y,W,h,True)
        det=a*d-b*c
        if max(abs(f),abs(g))<2e-14: break
        Y-=(d*f-b*g)/det
        W-=(-c*f+a*g)/det
    return Y,W,(d/det,-b/det,-c/det,a/det)

seeds=[]
y,w=0.,1.
for j in range(129):
    y,w,_=newton(j/64,y,w)
    seeds.append((y,w))

@cache
def center(x):
    y,w,M=newton(float(x),*seeds[round(64*x)])
    cv=lambda v:iv(F(round(v*2**44),2**44))
    return cv(y),cv(w),tuple(map(cv,M))

def enclosure(x,dx):
    # Localize H'_n via its value at the midpoint and the global bound
    # |H''_n| <= 2*binom(n+2,5) from its generating function.
    t=iv(x)
    h=cheb(t,K+1)
    hp=[Z,Z]
    for i in range(1,len(h)-1): hp.append(h[i]+t*hp[-1]-hp[-2])
    out=[]
    for i,v in enumerate(h):
        slope=min(comb(i+1,3)*S,hp[i].ab()+2*comb(i+2,5)*dx)
        rr=ceildiv(slope*dx,S)
        out.append(I(max(-i*S,v.l-rr),min(i*S,v.h+rr)))
    return out

def chart(x,dx):
    y,w,M=center(x)
    H=enclosure(x,dx)
    a,b,c,d=M
    assert (a*d-b*c).l>0 or (a*d-b*c).h<0
    f,g=residual(y,w,H)
    dy,dw=(a*f+b*g).ab(),(c*f+d*g).ab()
    R=max(2*max(dy,dw),S>>30)
    Y,W=ball(y,R),ball(w,R)
    if max(Y.ab(),W.ab())>7*S: return None,"domain"
    h,i,j,l=residual(Y,W,H,True)
    k=max((O-a*h-b*j).ab()+(a*i+b*l).ab(),
          (c*h+d*j).ab()+(O-c*i-d*l).ab())
    yr,wr=dy+ceildiv(k*R,S),dw+ceildiv(k*R,S)
    if max(yr,wr)>=R: return None,"box"
    return (ball(y,yr),ball(w,wr),H,k,R),"ok"

@cache
def end(x):
    v,msg=chart(x,0)
    assert v is not None,("endpoint",x,msg)
    return v[:2]

def check(x,dx):
    out,msg=chart(x,dx)
    if out is None: return None,msg
    Y,W,H,k,R=out
    y,w,_=center(x)
    for t in (x-F(dx,S),x+F(dx,S)):
        yy,ww=end(t)
        if max((yy-y).ab(),(ww-w).ab())>=R: return None,"glue"
    weight,b,_,_=build(Y,W)
    if weight.l<=0: return None,"weight"
    D=[O]+[ball(sum((b[m]*H[m-i-1] for m in range(i+2,N+1)),Z),slack)
            for i in range(1,N)]
    num=[v*w for v,w in zip(numfac,b)]
    Da=[t.ab() for t in D]
    dt=sum(Da[1:])+2*slack
    dp=sum(i*t for i,t in enumerate(Da[1:],1))+(2*N+2)*slack
    if dt>=S: return None,"denominator"
    for i in range(N,K): D.append(ball(Z,ceildiv(slack,4**(i-N))))
    for i in range(N+1,K): num.append(ball(Z,ceildiv(slack,4**(i-N))))
    c=[O]
    for n in range(1,K):
        c.append(num[n]-sum((D[i]*c[n-i] for i in range(1,n+1)),Z))
    E0=E1=slack
    for j in range(K):
        start=K-j
        decay=4**max(0,start-N)
        a0=sum(Da[start:])+ceildiv(2*slack,decay)
        a1=sum((i-start)*Da[i] for i in range(start,N))
        a1+=ceildiv((2*max(0,N-start)+2)*slack,decay)
        E0+=ceildiv(c[j].ab()*a0,S)
        E1+=ceildiv(c[j].ab()*a1,S)
    M0=ceildiv(E0*S,S-dt)
    M1=ceildiv(E1*S+dp*M0,S-dt)
    half=iv(F(1,2))
    co=[O]+[half*(H[i+1]-H[i-1]) for i in range(1,K)]
    co=[I(max(-S,t.l),min(S,t.h)) for t in co]
    amp=ball(sum((co[i]*c[i] for i in range(K)),Z),M0)
    if amp.l<=0: return None,"amplitude"
    phase=ball(sum((H[i]*c[i] for i in range(1,K)),Z),K*M0+M1)
    B=F(phase.ab(),amp.l)
    bp=F(max(0,phase.h),amp.l)
    def err(n):
        return F(sum((i-n)*c[i].ab() for i in range(n+1,K))
                 +max(0,K-n)*M0+M1,amp.l)
    eta,small,top=map(err,(1,50,101))
    lam=F(1,128)
    if top>=lam: return None,"top error"
    if lam**2*(1+B**2)>=1: return None,"phase"
    margin=(1-lam**2-max(2*(bp+lam),B/4)-4*B*lam
            -(2+4*max(B,lam))*(eta+small)-4*eta*small)
    if margin<=0: return None,"prefix error"
    return (k,weight.l,dt,margin,top,eta),"ok"

stats=[0,0,S,0,0,F(1),F(0),F(0)]
fails={}
def rec(m,h):
    x=F(2*m+1,1<<(h+1))
    v,msg=check(x,S>>(h+1))
    if v is None:
        fails[msg]=fails.get(msg,0)+1
        if h>=18: raise ArithmeticError((x,h,msg,stats,fails))
        rec(2*m,h+1)
        rec(2*m+1,h+1)
    else:
        k,w,t,g,p,e=v
        stats[:]=[stats[0]+1,max(stats[1],k),min(stats[2],w),
                  max(stats[3],t),max(stats[4],h),min(stats[5],g),
                  max(stats[6],p),max(stats[7],e)]
rec(0,-1)
assert center(F(0))[0].l==center(F(0))[0].h==0 and end(F(2))[0].l>0
n,k,w,t,h,g,p,e=stats
up=lambda x:F((x*100000).__ceil__(),100000)
down=lambda x:F((x*100000).__floor__(),100000)
print("q=2, all d>=101; cells,depth",n,h,"contraction<=",up(F(k,S)),
      "w>=",down(F(w,S)),"Dtail<=",up(F(t,S)),"prefix margin>=",down(g),
      "top error<=",up(p),"eta<=",up(e),"reasons for subdivision",fails)
```
