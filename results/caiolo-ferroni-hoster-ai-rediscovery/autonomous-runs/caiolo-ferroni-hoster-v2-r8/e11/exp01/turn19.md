```python
from fractions import Fraction
from math import asin, atan2, cos, pi, sin, sqrt
from scipy.optimize import brentq

# Independent end-to-end audit at high rank. Pole charts only PROPOSE rational
# x in (-1,0). Certify every prefix directly by QH*=C at that rational x:
# no gamma recurrence, pole error bound, or floating root count in the test.

def proposer(q):
    u=1/q
    e,f=1-u,(1-u)*(1-u*u)
    N=20
    A=[0]*3+[-u**(m-1)/(1-u**m) for m in range(3,N+1)]
    C=[0]*3+[u**(2*m-4)/((1-u**(m-1))*(1-u**m)) for m in range(3,N+1)]
    def solve(x,Y,W):
        H=[0.,1.]
        for _ in range(N): H.append(x*H[-1]-H[-2])
        for _ in range(24):
            v=e*Y
            w=f*W-u*v*v
            b,by,bw=[1.,-Y,W],[0.,-1.,0.],[0.,0.,1.]
            for m in range(3,N+1):
                a,c=A[m]*v,C[m]*w
                by.append(a*by[-1]+c*by[-2]+A[m]*e*b[-1]-C[m]*2*u*v*e*b[-2])
                bw.append(a*bw[-1]+c*bw[-2]+C[m]*f*b[-2])
                b.append(a*b[-1]+c*b[-2])
            def sm(t,k): return sum(t[m]*H[m-k] for m in range(3,N+1))
            p,r=Y-x+sm(b,2),W-1+sm(b,1)
            if max(abs(p),abs(r))<5e-14: return Y,W,b,H,v,w
            a,c,h,l=1+sm(by,2),sm(bw,2),sm(by,1),1+sm(bw,1)
            det=a*l-c*h
            Y-=(l*p-c*r)/det
            W-=(-h*p+a*r)/det
        raise ArithmeticError(("proposal Newton",q,x))
    seeds=[]
    y,w=0.,1.
    for j in range(129):
        y,w,*_=solve(j/64,y,w)
        seeds.append((y,w))
    def chart(theta):
        x=2*cos(theta)
        _,_,b,H,v,w=solve(x,*seeds[round(64*x)])
        T=complex(cos(theta),sin(theta))
        D=1+sum(T**k*sum(b[m]*H[m-k-1] for m in range(k+2,N+1))
                for k in range(1,N))
        num=sum(T**k*e*u**k*b[k]/(1-u**(k+1)) for k in range(N+1))
        c=num/D
        return atan2(c.imag,c.real),v/sqrt(w)
    def propose(d,j):
        def fn(theta):
            phi,_=chart(theta)
            return d*theta-j*pi-phi-asin(sin(theta)/128)
        theta=brentq(fn,(j-.5)*pi/d,(j+.5)*pi/d)
        _,s=chart(theta)
        root=sqrt(1+4*q/s**2)
        return Fraction(round(2**42*(root-1)/(root+1)),2**42)
    return propose

def audit(d,q):
    ga=[[1]]
    for n in range(1,d+1):
        a=ga[-1]
        ga.append([1]+[a[i-1]+q**i*a[i] for i in range(1,n)]+[1])
    propose=proposer(q)
    prev=0
    cuts=[]
    for j in range(1,d//2):
        t=propose(d,j)
        assert prev<t<1
        prev=t
        m,D=t.numerator,t.denominator
        # Hat means multiplied by D^(rank gap). C_g=m^g at x=-m/D.
        C=[1]
        Q=[1]
        for g in range(d+1):
            C.append(m*C[-1])
            Q.append(C[-1]-D*Q[-1])
        R=[1]
        P=[1]
        cross=[Q[1]]
        for n in range(1,d+1):
            a=[v*w for v,w in zip(ga[n],R)]
            R.append(-sum(v*Q[n-i] for i,v in enumerate(a)))
            a.append(R[n])
            P.append(sum(v*C[n-i] for i,v in enumerate(a)))
            cross.append(sum(v*Q[n-i+1] for i,v in enumerate(a)))
        # R=Q^{-1} in the infinity lattice; P=R*C. One cross term
        # accounts for the first outside flat. The inhomogeneous term,
        # divided by |A|, contributes m*P_d to the p_d coefficient.
        rows=[-ga[d][i]*P[d-i]*cross[i] for i in range(d+1)]
        rows[d]+=m*P[d]
        assert rows[d]==0 and rows[0]==(D-m)*P[d]
        pref=0
        for ell in range(d):
            pref+=rows[ell]
            assert (-1)**j*pref>0,("incidence sign",d,q,j,ell,t)
        cuts.append(t)
    print("q,d",q,d,"incidence-certified rational cuts, prefix signs:",
          len(cuts),len(cuts)*d,"first/last cut magnitude in x:",
          str(cuts[0]),str(cuts[-1]),flush=True)

for d,q in ((101,2),(102,2),(85,3),(66,9),(67,11),(64,25)):
    audit(d,q)
```
