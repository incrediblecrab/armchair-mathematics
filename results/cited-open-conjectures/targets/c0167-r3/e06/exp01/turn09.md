```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter

# Independent finite certificate starting directly at L < 32 (turn 8).
# Stop only inside the region checked by the 8,251 completions of turn 7.
# Every division below has a Fraction operand, including zero tail bounds.
Z, M, cap = Q(0), 4096, Q(57,16)
def fl(x): return x.__floor__()
def ce(x): return x.__ceil__()
def dn(x): return Q(fl(x*M),M)
def up(x): return Q(ce(x*M),M)
def sl(x): return Q(isqrt(fl(x*M*M)),M)
def su(x):
    y=sl(x)
    return y if y*y==x else y+Q(1,M)

def screen(a,b,l,L,g,G,ml,mu):
    # n in [a,b], spectral radius in [l,L], L_actual-t in [g,G].
    a=max(a,fl(2*l+1)+1)
    b=min(b,ce((L-g+1)**2+1)-1)
    if a>b: return "order"
    l=max(l,Q(2*(a-1),a))
    L=min(L,Q(b-1,2))
    t=max(l-G,sl(Q(a-1))-1)
    T=min(L-g,Q(b,2)-1)
    if l>L or t>T: return "spectral"
    p,B=1,b-1
    H=su(2*L)
    m0,m1=max(ml,a-1),mu
    for _ in range(7):
        old=(m0,m1,t,T,H,p,B)
        g=max(g,l-T)
        G=min(G,L-t)
        if g>G or g*g>=2*L: return "gap"
        # The two connected sign cores can be enlarged to partition V.
        # Hong on each core, plus at least one cross edge: m >= t^2+n/2.
        m0=max(m0,ce(t*t+Q(a,2)),ce((l*l+t*t+(l+t)**2/(b-2))/2))
        m1=min(m1,ce(L*(T+1))-1)
        if m0>m1: return "edges"
        t=max(t,dn(Q(m0)/L-1))
        disc=(b-2)*(2*m1*(b-1)-b*l*l)
        if disc<0 or Q(m1)-Q(a,2)<0: return "trace"
        T=min(T,su(Q(m1)-Q(a,2)),up((su(disc)-l)/(b-1)))
        if t>T: return "trace"
        c,C=Q(2*m0,b),min(L,Q(2*m1,a))
        if c>C: return "mean"
        e=min(2*L-g*g,2*m1-l*l-t*t)
        z0,z1=(l+t)/(b-2),(L+T)/(a-2)
        rem=e-(l+t)**2/(b-2)
        if rem<0: return "trace"
        rad=su(rem*Q(b-3,b-2))
        H=min(H,su(e),up(z1+rad))
        S=min(b+2*m1-(l+1)**2-(t+1)**2,
              b-2*l-1-max(Z,g-1,1-G)**2)
        if S<0: return "shifted trace"
        H=min(H,1+su(S))
        for j,h2 in ((Z,H*H),(z0,(z1-z0+rad)**2)):
            den=t-2*j+2-p
            if den>0:
                B=min(B,fl((2*m1-(a-1)*p-t*j*j+(T+H)*h2)/den))
        B=min(B,2*m1-(a-1)*p)
        if B<p or B<c: return "degree"
        p=max(p,fl(t*t/(4*B))+1)
        while p<=B and (4*B*p*(p-1+H)**2<=t**4 or
                4*(p*B)**3*(t+H)**2<=t**4*(t*t+B)**2):
            p+=1
        if p>B or p>C: return "deletion"
        for j,res in ((Z,e),(Q(1),S),(z0,rem+(b-2)*(z1-z0)**2)):
            k=l+1-j
            s=min(max(Z,k-C),Q(p,2))
            v=k-s
            row=max(Z,v*s*s+s*(s-2*v)*(C-v))
            diag=max(Z,c-L*j,l*j-C)
            if a*(row+diag**2)>(T+j)**2*G**2+(L+H)**2*res:
                return "rows"
        rho=Q(B+p)/(B+p+2*sl(Q(B*p)))
        U=Q(b*b,2)*rho
        off=max(Z,Q(a,2)-C-1,c+1-Q(b,2))
        deficit=max(Z,Q(a,2)-T-1)
        tail=max(Z,a-C-2-T)**2/(b-2)
        W=min((L-c)*(C+H),(B-c)*(C-p),
              (Q(b*b,4)-off**2-(t+1)**2-tail)/2)
        if W<0: return "variance"
        if U<=2*c*c: return "charge"
        if 2*(c*c+W)**2<=U*c*c:
            excess=U*W/(c*c+W)-2*W
        else:
            excess=max(Z,b*su(rho)-2*c)**2/2
        if excess<=off*off+deficit**2+tail: return "compression"
        Dmax=b*rho*W/(2*(c*c+W))
        if Dmax<=deficit: return "deficit"
        t=max(t,dn(Q(a,2)-1-Dmax))
        if t>T: return "deficit"
        if old==(m0,m1,t,T,H,p,B): break
    return (a,b,l,L,g,G,m0,m1)

stats=Counter()
deferred,boxes=set(),[]
def examine(box,split_order):
    r=screen(*box)
    if isinstance(r,str):
        stats[r]+=1
        return
    a,b,l,L,g,G,ml,mu=r
    if b<=10 and L<=cap:
        deferred.update(range(a,b+1))
        return
    if split_order and a<b:
        mid=(a+b)//2
        examine((a,mid,l,L,g,G,ml,mu),True)
        examine((mid+1,b,l,L,g,G,ml,mu),True)
    else:
        boxes.append(r)

# n>2L+1 and L>=2(n-1)/n exclude n<=4.
# n-1<(t+1)^2<33^2 gives n<=1089.
lcuts=sorted({Q(i) for i in range(1,33)}|{cap})
ncuts=[5,11,19,31,47,67,99,147,211,307,451,675,1090]
for l,L in zip(lcuts,lcuts[1:]):
    for j in range(ce(su(2*L))):
        for a,b1 in zip(ncuts,ncuts[1:]):
            examine((a,b1-1,l,L,Q(j),Q(j+1),a-1,(b1-1)*(b1-2)//2),True)

def show(stage):
    print(stage,"unresolved boxes",len(boxes),
          "max n",max((r[1] for r in boxes),default=None),
          "max L",str(max((r[3] for r in boxes),default=None)),flush=True)
show("Initial cover")
for stage in range(8):
    if not boxes: break
    previous,boxes=boxes,[]
    for a,b,l,L,g,G,ml,mu in previous:
        assert a==b
        lm,gm,mm=(l+L)/2,(g+G)/2,(ml+mu)//2
        ls=((l,lm),(lm,L)) if l<L else ((l,L),)
        gs=((g,gm),(gm,G)) if g<G else ((g,G),)
        ms=((ml,mm),(mm+1,mu)) if ml<mu else ((ml,mu),)
        for ll,LL in ls:
            for gg,GG in gs:
                for low,high in ms:
                    examine((a,b,ll,LL,gg,GG,low,high),False)
    show(stage+1)
    if len(boxes)>12000: break
print("Exclusions:",dict(stats))
print("Orders deferred solely to the previous exact graph check:",sorted(deferred))
if boxes: print("Unresolved example:",tuple(map(str,max(boxes))))
```
