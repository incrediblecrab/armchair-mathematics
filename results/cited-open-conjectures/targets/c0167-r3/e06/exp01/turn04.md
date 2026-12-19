```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
import sympy as sp

# Optimize the center of the previous edge charge, rather than fixing it
# at the mean. V is the population variance and c is the mean degree.
s,c,V = sp.symbols("s c V", positive=True)
assert sp.factor((V+(c-s)**2)/s**2 - V/(c*c+V)) == (
    (-V-c**2+c*s)**2/(s**2*(V+c**2)))
print("Optimal center s = c + V/c; nD <= (n^2 rho/2) V/(c^2+V).", flush=True)

M=4096
def fl(x): return x.__floor__()
def ce(x): return x.__ceil__()
def sl(x): return Q(isqrt(fl(x*M*M)),M)
def su(x):
    y=sl(x)
    return y if y*y==x else y+Q(1,M)
def dist(a,b,x): return max(a-x,x-b,0)

def test(n,l,L,g,G,ml=0,mu=10**6):
    # This box has fixed integer n, radius in [l,L], gap in [g,G].
    L=min(L,Q(n-1,2))
    if l>L or g*g>=2*L: return "domain"
    t=max(l-G,sl(Q(n-1))-1,0)
    T=min(L-g,Q(n,2)-1)
    if t>T: return "domain"
    e=2*L-g*g
    S=n-2*l-1-dist(g,G,1)**2
    if S<=0 or (l+t)**2 >= (n-2)*e: return "trace"
    m1=min(mu,ce(L*(T+1))-1)
    m0=max(ml,n-1,ce((l*l+t*t+(l+t)**2/(n-2))/2))
    if m0>m1: return "edges"

    H=min(su(e),1+su(S))
    for _ in range(5):
        old=(m0,m1,t,T,H)
        c0,c1=Q(2*m0,n),min(L,Q(2*m1,n))
        if c0>c1: return "mean"
        # Diagonal spectral measure of the unit all-ones vector:
        # E[(L-X)(X+H)] >= 0 gives V <= (L-c)(c+H).
        H=min(H,su(max(0,2*m1-l*l-t*t)),
              1+su(max(0,n+2*m1-(l+1)**2-(t+1)**2)))
        W=(L-c0)*(c1+H)
        B=min(n-1,fl((2*m1+(T+H)*min(e,H*H))/(t+2)))
        if B<=0: return "degree"
        for j in range(5):
            p=max(1,fl(t*t/(4*B))+1)
            if p>B or p>c1 or B<c0: return "degree"
            B1=min(B,2*m1-(n-1)*p)
            if t+2>p:
                B1=min(B1,fl((2*m1-(n-1)*p+(T+H)*min(e,H*H))/(t+2-p)))
            if B1==B: break
            B=B1
            if B<=0: return "degree"
        p=max(1,fl(t*t/(4*B))+1)
        if p>B or p>c1 or B<c0: return "degree"
        W=min(W,(B-c0)*(c1-p))
        rho=Q(B+p)/(B+p+2*sl(Q(B*p)))
        a=Q(n*n,2)*rho
        off=dist(c0,c1,Q(n,2)-1)
        d0=max(0,Q(n,2)-T-1)
        # In compression to 1-perp the trace of P(A+I)P is n-c-1.
        # After its top eigenvalue theta>=t+1, the other n-2 terms
        # have sum n-c-1-theta. The sum-of-squares lower bound is
        # increasing in theta >= (n-c-1)/(n-1), so evaluate at t+1.
        tail=max(0,n-c1-2-T)**2/Q(n-2)
        W=min(W,(Q(n*n,4)-off**2-(t+1)**2-tail)/2)
        if W<0: return "variance"
        # Bound max_{0<=v<=W} a*v/(c0^2+v)-2v exactly from above.
        if a<=2*c0*c0: return "charge"
        peak=max(0,Q(n,2)*su(rho)*c0-c0*c0)
        if 2*(c0*c0+W)**2 <= a*c0*c0:
            exc=a*W/(c0*c0+W)-2*W
        else:
            exc=max(0,n*su(rho)-2*c0)**2/2
        if exc<=off**2+d0**2+tail: return "opt-charge"
        Dmax=a*W/(n*(c0*c0+W))
        if Dmax<=d0: return "direct"
        t=max(t,Q(fl((Q(n,2)-1-Dmax)*M),M),Q(m0,1)/L-1)
        if t>T: return "direct"
        m0=max(m0,ce((l*l+t*t+(l+t)**2/(n-2))/2))
        if m0>m1: return "edges"
        # Sharpen the upper endpoint of t using the trace at m1,l.
        disc=(n-2)*(2*m1*(n-1)-n*l*l)
        if disc<0: return "trace"
        T=min(T,(su(disc)-l)/(n-1))
        if t>T: return "trace"
        m1=min(m1,ce(L*(T+1))-1)
        if m0>m1: return "edges"
        if old==(m0,m1,t,T,H): break

    for j,res in ((0,min(e,2*m1-l*l-t*t)),
                  (1,min(S,n+2*m1-(l+1)**2-(t+1)**2))):
        if res<0: return "trace"
        a=l+1-j
        s=min(max(a-c1,0),Q(p,2))
        v=a-s
        row=max(0,v*s*s+s*(s-2*v)*(c1-v))
        diag=c0 if j==0 else max(0,l-c1)
        if n*(diag**2+row)>(T+j)**2*G**2+(L+H)**2*res:
            return "rows"
    return (m0,m1)

stats=Counter()
boxes=[]
for n in range(3,111):
    for i in range(1,min(50,ce(Q(n-1,2)))):
        l,L=Q(i),min(Q(i+1),Q(99,2),Q(n-1,2))
        for j in range(ce(su(2*L))):
            g,G=Q(j),Q(j+1)
            r=test(n,l,L,g,G)
            if isinstance(r,tuple): boxes.append((n,l,L,g,G,*r))
            else: stats[r]+=1

def show(label):
    print(label,"open boxes:",len(boxes),
          "order range:",(min(x[0] for x in boxes),max(x[0] for x in boxes)) if boxes else None,
          "radius upper:",str(max(x[2] for x in boxes)) if boxes else None,flush=True)
show("Unit spectral boxes")
print("Coarse exclusions",dict(stats),flush=True)
for stage in range(3):
    nxt=[]
    for n,l,L,g,G,ml,mu in boxes:
        lm,gm=(l+L)/2,(g+G)/2
        mm=(ml+mu)//2
        ms=((ml,mm),(mm+1,mu)) if ml<mu else ((ml,mu),)
        for a,b in ((l,lm),(lm,L)):
            for h,k in ((g,gm),(gm,G)):
                for low,high in ms:
                    r=test(n,a,b,h,k,low,high)
                    if isinstance(r,tuple): nxt.append((n,a,b,h,k,*r))
    boxes=nxt
    show("Refinement "+str(stage+1))
    if not boxes or len(boxes)>3000: break
if boxes:
    print("Largest-order surviving box (n,Llo,Lhi,glo,ghi,mlo,mhi):",
          tuple(map(str,max(boxes))))
```
