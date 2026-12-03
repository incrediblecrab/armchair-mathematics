```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb
from random import Random
from time import monotonic

# Follow the (52,12,1) row by scaling ALL factors and moving through
# its face, rather than translating by an exposed term of one factor.
L=((0,2),(2,4),(2,7),(4,6),(4,7))
R=((0,6),(1,6),(2,4),(2,6),(4,6))
def refl(e): return tuple(sorted((-x)%14 for x in e))
seed=L+tuple(map(refl,R))+((0,7),)
arcs=((1,13),(3,11),(5,9),refl((3,5)),refl((5,7)))
rad=1024
U=tuple(rad**i for i in range(11))
def mul(A,B):
    C=Counter()
    for x,a in A.items():
        for y,b in B.items(): C[x+y]+=a*b
    return C
@cache
def arc(a,b):
    if b-a in (1,13): return {0:1}
    if (a,b) in seed: return {U[seed.index((a,b))]:1}
    t,u,v=next((t,u,v) for t,(u,v) in enumerate(seed) if a<u<b<v or u<a<v<b)
    i,j,k,l=sorted((u,v,a,b))
    A=mul(arc(i,j),arc(k,l))+mul(arc(i,l),arc(j,k))
    return {x-U[t]:c for x,c in A.items()}
def unpack(d):
    r=[]
    for _ in U:
        x=(d+512)%1024-512
        r.append(x)
        d=(d-x)//1024
    assert not d
    return tuple(r)
@cache
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def exponents(m,f):
    a,b,c,u,v=m
    K,L0,J,P,H,T=f
    return (-a,K-b,L0-K+a,-c,J-K+b-L0,H-K-v,-P,-b-u,b+u-T-H,T-u)

# Fix the minimum exponents -a, -c on the left (02,46) and
# -(b+u) on the right (reflected 24). The first forces k1=0.
# Write the other two allocations as s and K-s. On the right
# let X=(1+A'/D')/B', Y=A'/E' in the reflected seed (A',...,E').
# After selecting the minimal C' exponent the choice polynomial is
# X^(b-s)(X+z)^s(X+Y)^(c-K+s)(X+z+Y)^(K-s+v).
# P counts X's and j counts Y's. Select r of the latter from
# the (X+Y) slots; the remaining optional X slots are identical.
def row(m,f):
    a,b,c,u,v=m
    K,L0,J,P,H,T=f
    N=b+c+v
    out=Counter()
    for s in range(max(0,K-c),min(b,K)+1):
        wt=C(b,s)*C(c,K-s)
        left=[(h,wt*C(a,h)*C(b-s,L0+h)*C(c,J+h))
              for h in range(max(0,-L0,-J),min(a,b-s-L0,c-J)+1)]
        if not left: continue
        for j in range(max(0,H-P,-T),min(N-P,H,b+u-T)+1):
            ways=sum(C(c-K+s,r)*C(K-s+v,j-r)*C(K+v-j+r,P-b-c+K+r)
                     for r in range(max(0,j-(K-s+v),b+c-K-P),min(c-K+s,j)+1))
            right=ways*C(P,H-j)*C(b+u,T+j)
            if right:
                for h,x in left: out[K+v-P-a+h-j]+=x*right
    return out

def direct(m):
    a,b,c,u,v=m
    M={0:1}
    for e,n in zip(arcs,m):
        for _ in range(n): M=mul(M,arc(*e))
    rows={}
    for d,w in M.items():
        x=unpack(d)
        if (x[0],x[3],x[7])!=(-a,-c,-b-u): continue
        rows.setdefault(x[:10],Counter())[x[10]]+=w
    return rows

start=monotonic()
for m in ((1,1,1,0,0),(1,1,2,1,1),(2,1,1,1,0),(1,2,1,0,1)):
    a,b,c,u,v=m
    raw=direct(m)
    expected=len(raw)
    N=b+c+v
    for K,L0,J,P,H in product(range(b+c+1),range(-a,b+1),range(-a,c+1),
                              range(N+1),range(N+1)):
        for T in range(P-N,b+u+1):
            f=(K,L0,J,P,H,T)
            assert row(m,f)==raw.pop(exponents(m,f),{}), (m,f)
    assert not raw
    print("full Ptolemy and face formula agree:",m,expected,"nonempty full rows",flush=True)

def inspect(m,f):
    D=row(m,f)
    if not D: return None
    lo=min(D)
    r=tuple(D[q] for q in range(lo,max(D)+1))
    fall=False
    for x,y in zip(r,r[1:]):
        if fall and y>x: break
        fall|=y<x
    else:
        if all(y*y>=x*z for x,y,z in zip(r,r[1:],r[2:])):
            return lo,r
    print("CANDIDATE",seed,arcs,m,exponents(m,f),lo,r,flush=True)
    raise SystemExit
def minratio(lo,r):
    a,b,q=None,None,None
    for i,(l,y,h) in enumerate(zip(r,r[1:],r[2:]),1):
        if a is None or y*y*b<l*h*a: a,b,q=y*y,l*h,lo+i
    return (Fraction(a,b),q) if a is not None else (None,None)

for n in (*range(1,29),32,48,64,96,128):
    m=(n,n,2*n,n,n)
    f=(2*n,0,n,n,n,0)
    lo,r=inspect(m,f)
    assert lo==0 and len(r)==2*n+1
    if n<=3: print("dilation",n,"whole row",r,flush=True)
    if n in (1,2,3,8,16,32,48,64,96,128):
        ratio,q=minratio(lo,r)
        print("dilation",n,"weakest q",q,
              "ratio" if n<=3 else "floor(10^6 * ratio)",
              ratio if n<=3 else 10**6*ratio.numerator//ratio.denominator,flush=True)

rng=Random(801102)
best=None
tot=triples=longest=0
for _ in range(10000):
    a,b,c=(rng.randint(1,24) for i in range(3))
    u,v=(rng.randint(0,20) for i in range(2))
    m=(a,b,c,u,v)
    s=rng.randint(0,b)
    K=s+rng.randint(0,c)
    h=rng.randint(0,a)
    L0=rng.randint(0,b-s)-h
    J=rng.randint(0,c)-h
    r1=rng.randint(0,c-K+s)
    r2=rng.randint(0,K-s+v)
    j=r1+r2
    P=b-s+c-K+s-r1+rng.randint(0,K+v-j+r1)
    H=j+rng.randint(0,P)
    T=rng.randint(0,b+u)-j
    f=(K,L0,J,P,H,T)
    lo,rr=inspect(m,f)
    tot+=1
    triples+=max(0,len(rr)-2)
    longest=max(longest,len(rr))
    ratio,q=minratio(lo,rr)
    if ratio is not None and (best is None or ratio<best[0]):
        best=(ratio,m,f,exponents(m,f),q,rr[q-lo-1:q-lo+2])
print("unequal-power sampled face rows/interiors/longest:",tot,triples,longest)
print("lowest sampled ratio, powers, formula parameters, off-z exponents, q, triple:",best)
print("seconds",round(monotonic()-start,2))
```
