```python
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from math import gcd, prod, isqrt

def primes(n):
    n=abs(n); p=2; out=[]
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0: n//=p
        p=3 if p==2 else p+2
    return tuple(out+([n] if n>1 else []))

def insert(B,x):
    while x:
        k=x.bit_length()-1
        if k not in B:
            B[k]=x
            return
        x^=B[k]

def raw(I):
    a=min(I)
    return tuple(sorted(i-a for i in I))

def shape(I):
    R=raw(I); g=gcd(*R)
    return tuple(i//g for i in R)

def roots(H):
    _,u,v,w=H
    return -v*w,-u*w,-u*v

def local(e,p):
    bits=3 if p==2 else 2
    @lru_cache(None)
    def sc(n):
        assert n
        k=0
        while n%p==0: k^=1; n//=p
        if p==2: return (k<<2)|((n%8)//2)
        return (k<<1)|int(pow(n%p,(p-1)//2,p)!=1)
    L={}
    def add(a):
        s,t,u=map(sc,a)
        if s^t^u==0: insert(L,s|(t<<bits))
    for j in range(3):
        a=[e[j]-z for z in e]
        a[j]=prod(v for v in a if v)
        add(a)
    if p==2 and len(L)<bits:
        for n in range(1,32,2): add([n-4*z for z in e])
    v=1
    while v<=8*p*p*(e[-1]-e[0]) and len(L)<bits:
        for r in e:
            for m in (range(1,32,2) if p==2 else range(1,p)):
                a=[r+v*m-z for z in e]
                if all(a): add(a)
                if len(L)==bits: break
            if len(L)==bits: break
        v*=p
    if len(L)!=bits: return None
    D={}
    for c in range(1,1<<(2*bits)):
        if all((c&v).bit_count()%2==0 for v in L.values()): insert(D,c)
    return sc,bits,D.values()

@lru_cache(None)
def rank_bound(H):
    e=roots(H)
    P=[primes(prod(e[j]-e[k] for k in range(3) if j!=k)) for j in (0,1)]
    gens=[(p,1) for p in P[0]]+[(1,p) for p in (-1,)+P[1]]
    rows={}
    for p in sorted({2,*P[0],*P[1]}):
        dat=local(e,p)
        if dat is None: continue
        sc,bits,dual=dat
        loc=[sc(a)|(sc(b)<<bits) for a,b in gens]
        for c in dual:
            insert(rows,sum((((c&z).bit_count()%2)<<j) for j,z in enumerate(loc)))
        if len(gens)-len(rows)==2: break
    r=len(gens)-len(rows)-2
    assert r>=0
    return r

def addpt(e,P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,b=Q
    if x==z:
        if y==-b: return None
        m=F(sum((x-e[i])*(x-e[(i+1)%3]) for i in range(3)),2*y)
    else: m=F(b-y,z-x)
    h=m*m+sum(e)-x-z
    return h,m*(x-h)-y

def sq(n): return n>=0 and isqrt(n)**2==n
def sqrtQ(x):
    x=F(x)
    if sq(x.numerator) and sq(x.denominator):
        return F(isqrt(x.numerator),isqrt(x.denominator))

@lru_cache(None)
def finite(H):
    _,u,v,w=H; e=roots(H); b=u*v*w
    if (u+v+w)%2: return None
    m=(u+v+w)//2; x=m*m+sum(e); y=-m*x-b
    if x and y:
        dx=sum((x-e[j])*(x-e[(j+1)%3]) for j in range(3))
        den=4*y*y; num=dx*dx+den*(sum(e)-2*x)
        if all(num!=den*z for z in (*e,x)): return None
    if rank_bound(H): return None
    P=(0,b); E2={None,*((z,0) for z in e)}
    C={None}; V=P
    while V not in C:
        C.add(V)
        assert len(C)<=8
        V=addpt(e,V,P)
    G={addpt(e,V,W) for V in C for W in E2}
    if len(G)==8:
        extra=set()
        for V in G-E2:
            x,y=V; rs=[sqrtQ(x-z) for z in e]
            if None in rs: continue
            for signs in product((-1,1),repeat=3):
                a,c,d=[s*r for s,r in zip(signs,rs)]
                if a*c*d!=-y: continue
                h=a*c+c*d+d*a
                W=(x+h,-y-(a+c+d)*h)
                assert addpt(e,W,W)==V
                extra.update(addpt(e,W,D) for D in G)
                break
        G.update(extra)
    assert len(G) in (8,12,16)
    return tuple(t for t in sorted({F(V[0],b) for V in G if V and V[0]>0})
                 if all(sqrtQ(1+h*t) is not None for h in H))

bad=set(); positive=Counter()
for u,v,w in combinations(range(1,70),3):
    R=(0,u,v,w); g=gcd(u,v,w)
    ts=finite(tuple(i//g for i in R))
    if ts is None: continue
    for t in ts:
        t/=g; n,b=t.numerator,t.denominator
        s,q=b*b,n*b
        hits={j for j in range(w-69,70) if sq(s+q*j)}
        best,k=max((sum(j in hits for j in range(k,k+70)),k) for k in range(w-69,1))
        positive[best]+=1
        if best>=14:
            print("WIN",70,q,s+k*q,sorted(j-k for j in hits if k<=j<k+70))
            raise SystemExit
    bad.add(R)
print("forbidden anchored quartets, finite positive slopes by best count",
      len(bad),sorted(positive.items()),flush=True)

M=[(0,*S,w) for w in (12,13) for S in combinations(range(1,w),4)]
def good5(H):
    return any(len({z%5 for z in K})==4 and not rank_bound(shape(K)) for K in combinations(H,4))
def obstruct(I):
    return any(raw(K) in bad for K in combinations(I,4))
G={H for H in M if good5(H)}
S={H for H in M if H not in G and not obstruct(tuple(5*h for h in H))}
print("span, raw, good5 excluded, additional quartet excluded, left",
      [(w,*(sum(h[-1]==w for h in seq) for seq in (M,G,set(M)-G-S,S))) for w in (12,13)],flush=True)

counts=Counter(); remaining=set()
for H in S:
    A=tuple(5*h for h in H)
    for d in (1,2):
        for l in range(A[-1]-69,70-25*d):
            if l%5==0: continue
            n=min(69-A[-1],69-l-25*d)-max(0,-l)+1
            assert n>0
            counts[d,0]+=1; counts[d,1]+=n
            if not obstruct((*A,l,l+25*d)):
                counts[d,2]+=1; counts[d,3]+=n
                remaining.add(H)
print("d, joins, absolute placements, surviving joins, surviving absolute placements",
      [(d,*(counts[d,i] for i in range(4))) for d in (1,2)],
      "surviving distinct unit masks",len(remaining),flush=True)

# Require the remaining hits on the same pair of unit lanes and the same
# divisible-by-25 lane. All negative clauses here are proved obstructions.
from pysat.solvers import Solver
from pysat.card import CardEnc
open_cases=[]
for c in range(25):
    for r in (1,2):
        D=list(range(c,70,25))
        lanes=[list(range((c+sg*r)%5,70,5)) for sg in (-1,1)]
        I=sorted(D+lanes[0]+lanes[1])
        clauses=[[-(k+1) for k in K] for K in combinations(I,4) if raw(K) in bad]
        for L in lanes:
            for K in combinations(range(14),6):
                if raw(K) not in remaining:
                    clauses.append([-(L[k]+1) for k in K])
        top=70
        for L,lower,bound in [(I,True,14)]+[(L,False,6) for L in lanes]:
            cs=(CardEnc.atleast if lower else CardEnc.atmost)([i+1 for i in L],bound,top_id=top)
            top=cs.nv; clauses.extend(cs.clauses)
        with Solver(name="g3",bootstrap_with=clauses) as so:
            if so.solve():
                pos=set(so.get_model())
                open_cases.append((c,r,[i for i in I if i+1 in pos]))
print("joint support cases unsat, unresolved",50-len(open_cases),len(open_cases))
print("unresolved (divisible residue mod25, unit offset up to sign)",[v[:2] for v in open_cases])
if open_cases: print("first unresolved index support (not a square certificate)",open_cases[0][2])
```
