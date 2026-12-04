```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter

# Bound the remaining finite region L<65. Each box covers every real
# (L,L-t) and integer n in it; no graph sampling or floating-point tests.
M = 1024
def sl(x):
    return Q(isqrt(int(x*M*M)), M)
def su(x):
    s = sl(x)
    return s if s*s == x else s + Q(1,M)
def floor(x):
    return x.numerator // x.denominator
def ceil(x):
    return -floor(-x)
def dist(a,b,x):
    return max(a-x,x-b,0)

def rowcost(a,delta,c):
    # Lower convex support for d*(a-d)_+^2, evaluated at an upper
    # bound c on the mean degree. At v=a-s the cubic minus its tangent
    # is (d-v)^2*(d+2*v-2*a), nonnegative since 2*s <= delta.
    s = min(max(a-c,0), Q(delta,2))
    v = a-s
    return max(0, v*s*s + s*(a-3*v)*(c-v))

def check(l,L,g,G,na,nb):
    # Lower/upper endpoints for L, gap=L-t, and n, respectively.
    na=max(na, floor(2*l+1)+1, 3)
    nb=min(nb, ceil((L-g+1)**2+1)-1)
    if na>nb or g*g>=2*L:
        return "domain"
    t=max(Q(0),l-G,sl(Q(na-1))-1)
    T=L-g
    if t>T:
        return "domain"
    e=2*L-g*g
    S=nb-2*l-1-dist(g,G,1)**2
    if S<=0 or (l+t)**2 >= (nb-2)*e:
        return "trace"
    m0=max(na-1,ceil((l*l+t*t+(l+t)**2/(nb-2))/2))
    m1=ceil(L*(T+1))-1
    if m0>m1:
        return "edges"
    c0,c1=Q(2*m0,nb),min(L,Q(2*m1,na))
    if c0>c1:
        return "mean"

    H=min(su(e),1+su(S))
    ev=min(e,H*H)
    B=min(nb-1,floor((2*m1+(T+H)*ev)/(t+2)))
    if B<1:
        return "degree"
    for _ in range(6):
        p=max(1,floor(t*t/(4*B))+1)
        if p>c1 or B<c0 or p>B:
            return "degree"
        B1=min(B,2*m1-(na-1)*p)
        if t+2>p:
            B1=min(B1,floor((2*m1-(na-1)*p+(T+H)*ev)/(t+2-p)))
        if B1==B:
            break
        B=B1
        if B<1:
            return "degree"
    p=max(1,floor(t*t/(4*B))+1)
    if p>c1 or p>B:
        return "degree"

    # M=(A+gamma I)(A-LI), gamma=0,1. Edge codegree <= d_i-1.
    # Diagonal M_ii=d_i-gamma*L; eigenvalues give the upper bounds.
    for j,res in ((0,e),(1,S)):
        diag=c0 if j==0 else max(0,l-c1)
        low=na*(diag**2+rowcost(l+1-j,p,c1))
        high=(T+j)**2*G**2+(L+H)**2*res
        if low>high:
            return "row"+str(j)

    # P=I-J/n. In the 1 and 1-perp blocks of 2(A+I)-J,
    # n^2 >= (2c+2-n)^2 + 8 Var(d) + 4(t+1)^2.
    # Independently the exact edge charge gives nD <= k*Var(d).
    rho=Q(B+p)/(B+p+2*sl(Q(B*p)))
    k=Q(nb**2)*rho/(2*c0**2)
    if k<=2:
        return "charge"
    offset=max(0,Q(na,2)-c1-1,c0+1-Q(nb,2))
    V=min((L-c0)*(L+c0), (B-c0)*(c1-p),
          (Q(nb**2,4)-offset**2-(t+1)**2)/2)
    if V<0:
        return "variance"
    D0=max(0,Q(na,2)-T-1)
    if k*V<=na*D0 or (k-2)*V<=offset**2+D0**2:
        return "compression"
    return None

# First pass: wide n boxes at large orders. Only boxes still open are
# subdivided; the final open boxes are an outer cover, not candidates.
bands=[(i,min(i+7,255)) for i in range(3,256,8)]
bands += [(i,min(i+31,1023)) for i in range(256,1024,32)]
bands += [(i,min(i+127,4356)) for i in range(1024,4357,128)]
openboxes=[]
stats=Counter()
for i in range(1,65):
    l,L=Q(i),Q(i+1)
    for j in range(ceil(su(2*L))):
        g,G=Q(j),Q(j+1)
        for a,b in bands:
            if b<=2*l+1 or a>=(L-g+1)**2+1:
                continue
            why=check(l,L,g,G,a,b)
            if why is None:
                openboxes.append((l,L,g,G,a,b))
            else:
                stats[why]+=1

def summary(boxes):
    if not boxes:
        return "empty"
    return (len(boxes),str(max(x[1] for x in boxes)),max(x[5] for x in boxes))
print("Coarse cover (box count, L upper, n upper):",summary(openboxes),flush=True)
print("Coarse exclusions:",dict(stats),flush=True)
for stage in range(2):
    if not openboxes:
        break
    topL=max(x[1] for x in openboxes)
    topn=max(x[5] for x in openboxes)
    fresh=[]
    for l,L,g,G,a,b in openboxes:
        if L<topL-3 and b<topn-16:
            fresh.append((l,L,g,G,a,b))
            continue
        mid=(a+b)//2
        ns=[(a,mid),(mid+1,b)] if a<b else [(a,b)]
        for ll,LL in ((l,(l+L)/2),((l+L)/2,L)):
            for gg,GG in ((g,(g+G)/2),((g+G)/2,G)):
                for aa,bb in ns:
                    if check(ll,LL,gg,GG,aa,bb) is None:
                        fresh.append((ll,LL,gg,GG,aa,bb))
    openboxes=fresh
    print("Refined cover:",summary(openboxes),flush=True)
if openboxes:
    for label,key in (("order",lambda x:x[5]),("radius",lambda x:x[1])):
        x=max(openboxes,key=key)
        print("Open relaxation box at maximum",label,tuple(map(str,x)))
```
