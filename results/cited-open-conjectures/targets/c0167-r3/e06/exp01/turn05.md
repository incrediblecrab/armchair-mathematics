```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter

# Strengthen the minimum-degree deletion step. P projects onto the top
# two eigendirections of A, and -H <= lambda_n. Projecting ran(P) onto
# e_v-perp loses at most P_vv of the squared norm to ran(P)-perp.
# Thus t-lambda_2(G-v) <= (t+H) P_vv.
# With a=A e_v, t^2 P_vv <= a'Pa <= a'(A+HI)a/(t+H).
# The neighborhood induces at most d(d-1)/2 edges. Consequently
# t-lambda_2(G-v) <= d(d-1+H)/t^2.
# Independently P_uu <= d_u/(t^2+d_u) by applying (A+sI)^2
# at u with s=d_u/t. Thus P_vv <= d^2 B/[t^2(t^2+B)].
# Test both improvements against the Randić gain at a minimum vertex.

M=2048
def fl(x): return x.__floor__()
def ce(x): return x.__ceil__()
def sl(x): return Q(isqrt(fl(x*M*M)),M)
def su(x):
    y=sl(x)
    return y if y*y==x else y+Q(1,M)
def dn(x): return Q(fl(x*M),M)
def up(x): return Q(ce(x*M),M)
def dist(a,b,x): return max(0,a-x,x-b)

def check(n,l,L,g,G,ml,mu):
    if l>L or g*g>=2*L or 2*l+1>=n: return "domain"
    t=max(l-G,sl(Q(n-1))-1)
    T=min(L-g,Q(n,2)-1)
    if t>T: return "domain"
    z=n-2
    m0=max(ml,n-1,ce((l*l+t*t+(l+t)**2/z)/2))
    m1=min(mu,ce(L*(T+1))-1)
    p,B=1,n-1
    H=su(2*L-g*g)
    for it in range(7):
        if m0>m1: return "edges"
        old=(m0,m1,t,T,p,B,H)
        c,C=Q(2*m0,n),min(L,Q(2*m1,n))
        if c>C: return "mean"
        t=max(t,dn(Q(m0)/L-1))
        if t>T: return "trace"
        e=min(2*L-g*g,2*m1-l*l-t*t)
        a,A=(l+t)/z,(L+T)/z
        Z=e-z*a*a
        if Z<0: return "trace"
        rad=su(Z*Q(z-1,z))
        H=min(H,su(e),up(A+rad))
        # Cubic diagonal lower bounds, at shifts 0 and a.
        # (A^3)_ii >= (t-2j)d_i+t*j^2-(T+H)max_{k>=3}|lambda_k+j|^2.
        for j,h2 in ((0,H*H),(a,(A-a+rad)**2)):
            den=t-2*j+2-p
            if den>0:
                B=min(B,fl((2*m1-(n-1)*p-t*j*j+(T+H)*h2)/den))
        B=min(B,2*m1-(n-1)*p)
        if B<p or B<c: return "degree"
        p=max(p,fl(t*t/(4*B))+1)
        while p<=B and (4*B*p*(p-1+H)**2<=t**4 or
                4*(p*B)**3*(t+H)**2<=t**4*(t*t+B)**2):
            p+=1
        if p>B or p>C: return "deletion"

        # Shifted Frobenius costs on oriented edges and on the diagonal.
        # For j=a the centered tail is Z_actual+z*(a_actual-a)^2.
        for j,res in ((a,Z+z*(A-a)**2),
                      (Q(1),min(n+2*m1-(l+1)**2-(t+1)**2,
                                n-2*l-1-dist(g,G,1)**2)),
                      (Q(0),e)):
            if res<0: return "trace"
            k=l+1-j
            s=min(max(0,k-C),Q(p,2))
            v=k-s
            row=max(0,v*s*s+s*(s-2*v)*(C-v))
            diag=max(0,c-L*j,l*j-C)
            if n*(row+diag**2)>(T+j)**2*G**2+(L+H)**2*res:
                return "rows"

        rho=Q(B+p)/(B+p+2*sl(Q(B*p)))
        U=Q(n*n,2)*rho
        off=dist(c,C,Q(n,2)-1)
        d0=max(0,Q(n,2)-T-1)
        tail=max(0,n-C-2-T)**2/z
        W=min((L-c)*(C+H),(B-c)*(C-p),
              (Q(n*n,4)-off**2-(t+1)**2-tail)/2)
        if W<0: return "variance"
        if U<=2*c*c: return "charge"
        if 2*(c*c+W)**2<=U*c*c:
            exc=U*W/(c*c+W)-2*W
        else:
            exc=max(0,n*su(rho)-2*c)**2/2
        if exc<=off**2+d0**2+tail: return "compression"
        Dmax=U*W/(n*(c*c+W))
        if Dmax<=d0: return "direct"
        t=max(t,dn(Q(n,2)-1-Dmax))
        if t>T: return "direct"
        m0=max(m0,ce((l*l+t*t+(l+t)**2/z)/2))
        disc=z*(2*m1*(n-1)-n*l*l)
        if disc<0: return "trace"
        T=min(T,up((su(disc)-l)/(n-1)))
        if t>T: return "trace"
        m1=min(m1,ce(L*(T+1))-1)
        if old==(m0,m1,t,T,p,B,H): break
    return (m0,m1) if m0<=m1 else "edges"

stats=Counter()
def trybox(lst,n,l,L,g,G,ml,mu):
    r=check(n,l,L,g,G,ml,mu)
    if isinstance(r,tuple): lst.append((n,l,L,g,G,*r))
    else: stats[r]+=1

boxes=[]
for n in range(5,100):
    for i in range(1,min(23,ce(Q(n-1,2)))):
        l,L=Q(i),min(Q(i+1),Q(n-1,2))
        for j in range(ce(su(2*L))):
            trybox(boxes,n,l,L,Q(j),Q(j+1),n-1,n*(n-1)//2)

def show(label):
    print(label,len(boxes),"boxes; n range",
          (min(q[0] for q in boxes),max(q[0] for q in boxes)) if boxes else None,
          "L upper",str(max(q[2] for q in boxes)) if boxes else None,flush=True)
show("Unit cover:")
for stage in range(4):
    if not boxes: break
    fresh=[]
    for n,l,L,g,G,ml,mu in boxes:
        lm,gm,mm=(l+L)/2,(g+G)/2,(ml+mu)//2
        for ll,LL in ((l,lm),(lm,L)):
            for gg,GG in ((g,gm),(gm,G)):
                for low,high in (((ml,mm),(mm+1,mu)) if ml<mu else ((ml,mu),)):
                    trybox(fresh,n,ll,LL,gg,GG,low,high)
    boxes=fresh
    show("Refinement "+str(stage+1)+":")
    if len(boxes)>4000: break
print("Exclusion counts:",dict(stats))
if boxes:
    print("Maximum-order relaxation box:",tuple(map(str,max(boxes))))
    print("Smallest-order relaxation box:",tuple(map(str,min(boxes))))
```
