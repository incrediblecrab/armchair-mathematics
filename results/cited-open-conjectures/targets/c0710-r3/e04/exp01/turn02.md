```python
from itertools import combinations
from functools import lru_cache, reduce
from math import gcd, isqrt, prod
from fractions import Fraction as F
from collections import Counter
import sympy as sp
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def canonical(I):
    a=I[0]; g=gcd(*(i-a for i in I[1:]))
    J=tuple((i-a)//g for i in I)
    return min(J,tuple(J[-1]-i for i in J[::-1]))

def roots(I):
    _,u,v,w=I
    return (-v*w,-u*w,-u*v)

def screen(I):
    _,u,v,w=I
    r=roots(I); A=-sum(r); B=sum(s*t for s,t in combinations(r,2))
    X=(u+v+w)**2-4*A
    Y=-8*u*v*w-(u+v+w)*X
    if not Y: return True
    D=(3*X*X+8*A*X+16*B)**2
    return any(D==(16*A+8*X+T)*Y*Y for T in (4*X,*(16*t for t in r)))

def insert(b,x):
    for y in b: x=min(x,x^y)
    if x:
        b.append(x); b.sort(reverse=True)

@lru_cache(None)
def primes(n):
    return tuple(map(int,sp.factorint(n)))

@lru_cache(None)
def loc(n,p):
    assert n
    v=0
    while n%p==0:
        n//=p; v^=1
    if p==2:
        t=n%8
        return v | (2 if t in (3,7) else 0) | (4 if t in (3,5) else 0)
    return v | ((pow(n%p,(p-1)//2,p)!=1)<<1)

def local_basis(r,p):
    # Kummer coordinates of (x,y) are [x-r0], [x-r1].
    # p-adic points suffice: require only that the cubic be a local square.
    m=3 if p==2 else 2
    b=[]
    for i in range(3):
        h=[r[i]-s for s in r]
        h[i]=prod(t for t in h if t)
        insert(b,loc(h[0],p)|(loc(h[1],p)<<m))
    def take(x,den):
        h=[x-den*s for s in r]
        if 0 not in h:
            a,b1,c=(loc(t,p) for t in h)
            if a^b1^c==0: insert(b,a|(b1<<m))
    # |E(Q_p)/2E(Q_p)|=4 for odd p, 8 at 2; no incomplete
    # local sample is ever used to rule out a global squareclass.
    if p==2:
        for x in range(1,32,2): take(x,4)
    for e in range(18):
        if len(b)==m: break
        for k in range(1, min(2*p+8,80)):
            if k%p==0: continue
            for s in r:
                take(s+k*p**e,1)
                take(s-k*p**e,1)
            if len(b)==m: break
    return b if len(b)==m else None

@lru_cache(None)
def descent(I):
    r=roots(I)
    ps=primes(2*prod(abs(x-y) for x,y in combinations(r,2)))
    S=(-1,*ps); n=len(S)
    # Away from 2*disc both global characters have even valuation.
    # Since r is increasing, x-r[0] cannot be negative at a real point.
    rows=[1]; missing=[]
    for p in ps:
        b=local_basis(r,p)
        if b is None:
            missing.append(p); continue
        m=3 if p==2 else 2
        cols=[loc(s,p) for s in S]
        cols+= [v<<m for v in cols]
        for j in range(1,1<<(2*m)):
            if all((t&j).bit_count()%2==0 for t in b):
                row=sum((((c&j).bit_count()&1)<<i) for i,c in enumerate(cols))
                insert(rows,row)
    dim=2*n-len(rows)
    assert dim>=2
    return dim,tuple(missing)

def sq(n):
    return n>=0 and isqrt(n)**2==n
def sqF(z):
    return sq(z.numerator) and sq(z.denominator)

def finite_slopes(I):
    _,u,v,w=I; r=roots(I); A=-sum(r); B=sum(a*b for a,b in combinations(r,2))
    P=(F(0),F(u*v*w))
    def add(P,Q):
        if P is None: return Q
        if Q is None: return P
        x,y=P; z,t=Q
        if x==z and y==-t: return None
        m=(3*x*x+2*A*x+B)/(2*y) if x==z else (t-y)/(z-x)
        h=m*m-A-x-z
        return h,m*(x-h)-y
    # All seed images have the same Kummer coordinates as P, so lie
    # in P+2E(Q). Mazur: with full 2-torsion, 2E_tors is cyclic of
    # order 1,2,3 or 4. In the 3-case, P has order 3 or 6 and 2P
    # generates 2E_tors. List an over-cover of the coset and filter.
    double=add(P,P)
    candidates=[None,double]
    if double: candidates.append((double[0],-double[1]))
    for i,t in enumerate(r):
        candidates.append((F(t),F(0)))
        B0=prod(t-z for j,z in enumerate(r) if j!=i)
        if not sq(B0): continue
        for x in (t+isqrt(B0),t-isqrt(B0)):
            y2=prod(x-z for z in r)
            if sq(y2):
                candidates.extend([(F(x),F(isqrt(y2))),(F(x),F(-isqrt(y2)))])
    L=set()
    for Q in candidates:
        T=add(P,Q)
        if T:
            l=T[0]/(u*v*w)
            if l and all(1+j*l>0 and sqF(1+j*l) for j in I): L.add(l)
    return tuple(sorted(L))

C=sorted({canonical((0,*c)) for c in combinations(range(1,57),3)})
eligible=[I for I in C if screen(I)]
dims=Counter(); resolved={}; missed=Counter()
for I in eligible:
    d,missing=descent(I)
    dims[d]+=1
    missed.update(missing)
    if d==2: resolved[I]=finite_slopes(I)
print("canonical 4-shapes up to 56, screened, descent dimension distribution, missing places:",
      len(C),len(eligible),sorted(dims.items()),dict(missed))
print("rank-zero up to 18 / 56:",sum(I[-1]<=18 for I in resolved),len(resolved))
print("rank-zero shapes with nonconstant positive-term solutions:",
      [(I,tuple(map(str,L))) for I,L in resolved.items() if L])

bad=set(); windows=0; best=None
for I,L in resolved.items():
    w=I[-1]
    for h in range(1,56//w+1):
        for rev in (0,1):
            J=tuple(sorted(h*(w-i if rev else i) for i in I))
            for l0 in L:
                l=(-l0/(1+w*l0) if rev else l0)/h
                a,q=l.denominator**2,l.denominator*l.numerator
                hits=[(i,isqrt(a+i*q)) for i in range(J[-1]-56,57) if sq(a+i*q)]
                for s in range(J[-1]-56,1):
                    windows+=1
                    H=[(i-s,y) for i,y in hits if s<=i<=s+56]
                    if best is None or len(H)>best: best=len(H)
                    if len(H)>=13:
                        print("WIN",57,a+s*q,q,H); raise SystemExit
            bad.add(J)

def ruled(I):
    return any(canonical(J) in resolved for J in combinations(I,4))
def splits(I):
    # In a parametrization of the three base hits, the quartic for a
    # further hit at z splits over Q when two of z-i have square ratio.
    def split(B,z):
        return any(sq((z-i)*(z-j)) for i,j in combinations(B,2))
    return [(B,tuple(sorted(set(I)-set(B)))) for B in combinations(I,3)
            if all(split(B,z) for z in set(I)-set(B))]

short=[(0,*s) for s in combinations(range(1,19),4)]
surv={canonical(I) for I in short if not ruled(I)}
print("resolved oriented short fives / total",sum(map(ruled,short)),len(short))
print("unresolved canonical short fives; with two split quartics:",len(surv),
      sum(bool(splits(I)) for I in surv))
print("distinct forbidden fours, slope-windows, maximum:",len(bad),windows,best)

clauses=[[1]]+[[-(i+s+1) for i in J] for J in sorted(bad) for s in range(57-J[-1])]
card=CardEnc.equals(list(range(1,58)),bound=13,top_id=57,encoding=EncType.seqcounter)
old=(0,7,9,10,13,22,26,30,45,48,50,51,55)
print("previous model killed by",next((J for J in combinations(old,4) if canonical(J) in resolved),None))
with Solver(name="g4",bootstrap_with=clauses+card.clauses) as so:
    sat=so.solve()
    print("SAT",sat)
    if sat:
        P=tuple(sorted(v-1 for v in so.get_model() if 1<=v<=57))
        assert not ruled(P) and len(P)==13
        print("model (not a square progression)",P)
        U={canonical(J) for J in combinations(P,5)}
        for name,S in [("short",sorted((I for I in U if I[-1]<=18),key=lambda I:(I[-1],I))),
                       ("double-split",sorted((I for I in U if splits(I)),key=lambda I:(I[-1],I)))]:
            print(name,len(S),"first targets and charts",[(I,splits(I)[:1]) for I in S[:12]])
```
