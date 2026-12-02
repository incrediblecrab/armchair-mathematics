```python
from fractions import Fraction as F
from math import hypot

# Test whether the monotonicity derivative bound can be removed. At a
# continuous fixed point, B_{v,w}(t)=B_{s,1}(sqrt(w)*t), s=v/sqrt(w).
# If B=(1-x*t+t^2)D with ||D-1||_1<1, its only closest zeros are
# exp(+-i*theta). Equal s therefore forces equal sqrt(w), then equal x.
# Thus s(x) is injective; s(0)=0 and s(2)>0 imply it is increasing.

def cert(Q,radius):
    u=F(1,Q)
    r=F(1,32)
    V=2+radius
    W=1+radius+u*V**2
    def step(m,b,c):
        return (V*u**(m-1)*b+W*u**(2*m-4)*c/(1-u**(m-1)))/(1-u**m)
    T=step(3,1+radius,2+radius)
    if step(4,T,1+radius)>T*r or step(5,r,1)>r*r: return
    Ey=T/(1-r)**2
    E=T*(2-r)/(1-r)**2
    if E>=radius: return
    J=2*E/(radius-E)
    wmin=(1-u)*(1-u*u)*(1-E)-u*(2+Ey)**2
    if J>=1 or wmin<=0: return
    V=2+Ey
    W=1+E
    T=step(3,1+E,2+Ey)
    if step(4,T,1+E)>T*r or step(5,r,1)>r*r: return
    y=r*u
    dt=T/(1-r)**3
    dp=T/(1-r)**4
    if dt>=1: return
    cpos=T/(1-r)**2
    cabs=(2+Ey)*u+cpos
    n2=(1+E)*u**2+T*u**3/(1-y)
    n2p=2*(1+E)*u**2+T*u**3*(3-2*y)/(1-y)**2
    d1=T/(1-r)**2
    h0=cabs+n2+(dt-d1)
    h1=cabs+n2p+(dp-d1)
    m0=h0/(1-dt)
    m1=(h1+dp*m0)/(1-dt)
    if m0>=1: return
    eta=(m1-m0)/(1-m0)
    B=m1/(1-m0)
    bp=(cpos+m1-cabs)/(1-m0)
    lam=F((eta*100000).__floor__()+1,100000)
    if lam**2*(1+B**2)>=1: return
    margin=1-lam**2-max(2*(bp+lam),B/4)-4*B*lam-4*eta*(1+lam+B+eta)
    if margin>0: return margin,J,wmin,dt,eta

for Q in range(2,26):
    good=[(m,r) for i in range(2,65) for r in [F(i,32)]
          for m in [cert(Q,r)] if m is not None]
    if good:
        (margin,J,wmin,dt,eta),r=max(good)
        down=lambda z:F((z*10**5).__floor__(),10**5)
        up=lambda z:F((z*10**5).__ceil__(),10**5)
        print("all q >=",Q,"radius",r,"prefix margin >=",down(margin),
              "J <=",up(J),"w >=",down(wmin),"||D-1|| <=",up(dt),"eta <=",up(eta))
        break

def coeff(u,Y,W,n):
    v=(1-u)*Y
    w=(1-u)*(1-u*u)*W-u*v*v
    b=[1,-Y,W]
    for m in range(3,n+1):
        b.append((-v*u**(m-1)*b[-1]+w*u**(2*m-4)*b[-2]/(1-u**(m-1)))/(1-u**m))
    return b

def cheb(x,n):
    h=[0,1]
    for _ in range(n): h.append(x*h[-1]-h[-2])
    return h

def res(x,u,Y,W,h,n):
    b=coeff(u,Y,W,n)
    return (Y-x+sum(b[m]*h[m-2] for m in range(3,n+1)),
            W-1+sum(b[m]*h[m-1] for m in range(3,n+1)))

def scout(q):
    u=1/q
    Y,W=0.,1.
    lo=[float("inf")]*7
    hi=[-v for v in lo]
    for j in range(201):
        x=j/100
        h=cheb(x,48)
        for k in range(15):
            f,g=res(x,u,Y,W,h,20)
            if max(abs(f),abs(g))<4e-14: break
            a,c=res(x,u,Y+1e-6,W,h,20)
            b,e=res(x,u,Y,W+1e-6,h,20)
            a,b,c,e=(a-f)*1e6,(b-f)*1e6,(c-g)*1e6,(e-g)*1e6
            det=a*e-b*c
            if abs(det)<1e-8: break
            Y-=(e*f-b*g)/det
            W-=(-c*f+a*g)/det
        if max(map(abs,res(x,u,Y,W,h,20)))>1e-10:
            print("scout failed at q,x",q,x,flush=True)
            return
        w=(1-u)*(1-u*u)*W-u*((1-u)*Y)**2
        n=40
        B=coeff(u,Y,W,n)
        D=[1]+[sum(B[m]*h[m-i-1] for m in range(i+2,n+1)) for i in range(1,n)]
        N=[(1-u)*u**i*B[i]/(1-u**(i+1)) for i in range(n)]
        c=[1.]
        for k in range(1,n):
            c.append(N[k]-sum(D[i]*c[k-i] for i in range(1,k+1)))
        a=1+sum(c[k]*(h[k+1]-h[k-1])/2 for k in range(1,n))
        phase=sum(c[k]*h[k] for k in range(1,n))/a
        eta=sum((k-1)*abs(c[k]) for k in range(2,n))/abs(a)
        es=[sum(c[k]*h[k-i] for k in range(i,n))/a for i in range(1,n)]
        v=[sum(abs(y) for y in D[1:]),a,phase,eta,max(map(abs,es)),
           sum(i*abs(y) for i,y in enumerate(es,1)),w]
        lo=[min(t,s) for t,s in zip(lo,v)]
        hi=[max(t,s) for t,s in zip(hi,v)]
    print("scout q",q,"max Dtail,min a,min/max phase,max eta,max actual error,"
          " max weighted error,min w",
          [round(t,5) for t in (hi[0],lo[1],lo[2],hi[2],hi[3],hi[4],hi[5],lo[6])],
          flush=True)

for q in (2,3,4,5,7,8,9,11,13): scout(q)

# Check exact scaling of the pole-defining entire function; no fixed point
# or special relation between x and Y,W is needed for this identity.
def parameters(v,w,u):
    return v/(1-u),(w+u*v*v)/((1-u)*(1-u*u))
count=0
for q in (2,3,4,5,7,11):
    u=F(1,q)
    for s,rho in ((F(7,5),F(6,7)),(F(13,9),F(4,3))):
        b=coeff(u,*parameters(s,1,u),24)
        c=coeff(u,*parameters(s*rho,rho*rho,u),24)
        assert all(v==rho**i*z for i,(v,z) in enumerate(zip(c,b)))
        count+=len(c)
print("exact pole-scaling coefficient identities",count)
```
