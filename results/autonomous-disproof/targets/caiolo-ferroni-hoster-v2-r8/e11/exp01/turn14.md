```python
from fractions import Fraction as F
from math import cos, sin, pi
from scipy.optimize import root

# Diagnose the remaining small fields using the actual dominant-pole phase,
# not a complex-box worst case. Floats below are scouting only. The last
# computation checks the coefficient extraction by two exact rational routes.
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

def residual(x,u,Y,W,h,n):
    b=coeff(u,Y,W,n)
    return (Y-x+sum(b[m]*h[m-2] for m in range(3,n+1)),
            W-1+sum(b[m]*h[m-1] for m in range(3,n+1)))

def nd(x,u,Y,W,h,n):
    b=coeff(u,Y,W,n)
    # D_0=1 at the fixed point. Use the backwards coefficients of B/(1-xt+t^2).
    D=[1]+[sum(b[m]*h[m-i-1] for m in range(i+2,n+1)) for i in range(1,n)]
    N=[(1-u)*u**i*b[i]/(1-u**(i+1)) for i in range(n)]
    return N,D

for q in (2,3,4,5,7,8,9,11,13,16):
    u=1/q
    last=[0,1]
    lo=[float("inf")]*7
    hi=[-v for v in lo]
    minrho=1e9
    for j in range(201):
        x=j/100
        h=cheb(x,64)
        ans=root(lambda z: residual(x,u,*z,h,20),last,tol=1e-12)
        Y,W=last=ans.x
        assert max(map(abs,residual(x,u,Y,W,h,20)))<1e-10
        w=(1-u)*(1-u*u)*W-u*((1-u)*Y)**2
        N,D=nd(x,u,Y,W,h,40)
        c=[1.]
        for k in range(1,40):
            c.append(N[k]-sum(D[i]*c[k-i] for i in range(1,k+1)))
        a=1+sum(c[k]*(h[k+1]-h[k-1])/2 for k in range(1,40))
        b=sum(c[k]*h[k] for k in range(1,40))/a
        eta=sum((k-1)*abs(c[k]) for k in range(2,40))/abs(a)
        # Exact short-prefix errors, approximated here for diagnosis.
        es=[sum(c[k]*h[k-i] for k in range(i,40))/a for i in range(1,39)]
        emax=max(map(abs,es))
        # For long prefixes error terms are summable, not proportional to length.
        eweighted=sum((i+1)*abs(e) for i,e in enumerate(es))
        v=[sum(abs(y) for y in D[1:]),a,b,eta,emax,eweighted,w]
        lo=[min(t,s) for t,s in zip(lo,v)]
        hi=[max(t,s) for t,s in zip(hi,v)]
    print("q",q,"scout: max ||Dtail||, min a, [min b,max b], max eta,",
          "max actual |e_i|, max sum i|e_i|, min w:",
          [round(t,5) for t in (hi[0],lo[1],lo[2],hi[2],hi[3],hi[4],hi[5],lo[6])],
          flush=True)

# For arbitrary rational parameter values (not assumed at a pole),
# truncated B(t)=(1-x*t+t^2)D(t)+r0+r1*t with exact Euclidean remainder.
n=24
for q in (2,3,5,7):
    u=F(1,q)
    for x,Y,W in ((F(1,4),F(1,5),F(9,8)),(F(13,7),F(7,4),F(6,5))):
        b=coeff(u,Y,W,n)
        h=cheb(x,n+2)
        D=[sum(b[m]*h[m-k-1] for m in range(k+2,n+1)) for k in range(n-1)]
        rem=residual(x,u,Y,W,h,n)
        r0=1-D[0]
        r1=b[1]+x*D[0]-D[1]
        assert r0==-rem[1] and r1==-rem[0]+x*rem[1]
        for k in range(n+1):
            bk=sum(v*D[k-i] for i,v in enumerate((1,-x,1)) if 0<=k-i<len(D))
            assert bk+(r0 if k==0 else r1 if k==1 else 0)==b[k]
print("exact backward-division coefficient identities:",8*(n+1))
```
