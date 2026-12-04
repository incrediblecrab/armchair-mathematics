```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from random import Random
import sympy as sp
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Final coverage audit. In addition to asking SAT, lower-bound the number
# of NEW complete five-shape lists needed, even allowing spans up to 56.
# The certificate will consist only of weighted, auditable 57-bit masks.
N=57
def sq(x): return x>=0 and isqrt(x)**2==x
def sqf(x): return sq(x.numerator) and sq(x.denominator)
@lru_cache(None)
def norm(V):
    g=gcd(*V)
    U=tuple(z//g for z in V)
    return min(U,tuple(U[-1]-z for z in U[::-1]))
def canon(J): return norm(tuple(z-J[0] for z in J))
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(n).items())
@lru_cache(None)
def data(u,v,w):
    h=w*(v-u); k=u*(w-v)
    g=prod(p**(e//2) for p,e in fac(gcd(h,k)))
    return h//g**2,k//g**2,g
def curve(J): return data(*(z-J[0] for z in J[1:]))[:2]
def screen(I):
    _,u,v,w=I
    r=(-v*w,-u*w,-u*v); A=-sum(r); B=sum(s*t for s,t in combinations(r,2))
    X=(u+v+w)**2-4*A; Y=-8*u*v*w-(u+v+w)*X
    return not Y or any((3*X*X+8*A*X+16*B)**2==(16*A+8*X+T)*Y*Y
                        for T in (4*X,*(16*t for t in r)))
def insert(b,x):
    for y in b: x=min(x,x^y)
    if x: b.append(x); b.sort(reverse=True)
@lru_cache(None)
def loc(n,p):
    assert n
    v=0
    while n%p==0: n//=p; v^=1
    if p==2:
        t=n%8
        return v|(2 if t in (3,7) else 0)|(4 if t in (3,5) else 0)
    return v|(int(pow(n%p,(p-1)//2,p)!=1)<<1)
def local(r,p):
    m=3 if p==2 else 2
    b=[]
    for i in range(3):
        h=[r[i]-x for x in r]; h[i]=prod(t for t in h if t)
        insert(b,loc(h[0],p)|(loc(h[1],p)<<m))
    def take(x,den):
        h=[x-den*y for y in r]
        if all(h):
            a,c,d=(loc(z,p) for z in h)
            if a^c^d==0: insert(b,a|(c<<m))
    if p==2:
        for x in range(1,32,2): take(x,4)
    for e in range(18):
        if len(b)==m: break
        for j in range(1,min(2*p+8,80)):
            if j%p:
                for s in r:
                    take(s+j*p**e,1); take(s-j*p**e,1)
            if len(b)==m: break
    return b if len(b)==m else None
@lru_cache(None)
def upper(E):
    h,k=E; r=(-h,0,k); ps=[p for p,e in fac(2*h*k*(h+k))]
    S=(-1,*ps); rows=[1]
    for p in ps:
        b=local(r,p)
        if b is None: continue
        m=3 if p==2 else 2
        cols=[loc(z,p) for z in S]; cols += [z<<m for z in cols]
        for j in range(1,1<<(2*m)):
            if all(not ((z&j).bit_count()%2) for z in b):
                insert(rows,sum((((z&j).bit_count()%2)<<n) for n,z in enumerate(cols)))
    return 2*len(S)-len(rows)-2

four={canon((0,*c)) for c in combinations(range(1,57),3)}
analytic={(0,1,31,32),(0,23,31,54),(0,23,24,47),(0,3,37,40),(0,4,41,45),(0,24,29,53)}
zero=analytic|{I for I in four if screen(I) and not upper(curve(I))}
assert len(zero)==232
first={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
 (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
 (0,4,7,10,14),(0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,5,6,7,12),
 (0,5,7,9,14),(0,1,3,7,15),(0,3,8,13,16),(0,7,9,11,18),
 (0,2,4,5,8),(0,2,12,20,27),(0,2,23,32,48),(0,20,24,27,56),(0,7,13,31,52),
 (0,1,2,5,8),(0,1,4,10,12),(0,2,3,6,12),(0,3,6,8,15),(0,1,2,10,18),
 (0,2,9,10,18),(0,3,8,12,18),(0,4,8,13,18),(0,5,9,10,18)}
zeroE={curve(I) for I in zero}
new=set(); census=Counter()
for c in combinations(range(1,57),4):
    if gcd(*c)!=1: continue
    I=(0,*c)
    if I>tuple(I[-1]-z for z in I[::-1]): continue
    E=[curve(J) for J in combinations(I,4)]
    byfour=bool(zeroE.intersection(E))
    if not byfour and I not in first and len(set(E))<5:
        if any(E.count(e)>1 and upper(e)==1 for e in set(E)): new.add(I)
    tag="four" if byfour else "five" if I in first or I in new else "open"
    census["all",tag]+=1
    if I[-1]<=18: census["short",tag]+=1
five=first|new
assert len(new)==85 and len(five)==119
print("canonical five-shape census after all proved lists",sorted(census.items()),flush=True)
oriented=Counter()
for c in combinations(range(1,19),4):
    J=(0,*c)
    tag="four" if any(canon(K) in zero for K in combinations(J,4)) else "five" if canon(J) in five else "open"
    oriented[tag]+=1
print("oriented five-shapes starting at 0, span<=18",dict(oriented),flush=True)

# Recheck all rank-zero slope lists and every nonconstant slope window.
# Nagell-Lutz on an integral short model implies 9*x and 9*(-hk)/x
# integral for any nonzero torsion abscissa on y²=x(x+h)(x-k).
bench=[(n,isqrt(1+24*n)) for n in range(N) if sq(1+24*n)]
assert len(bench)==12
tests=0; best=None; nonempty={}
for I in sorted(zero):
    _,u,v,w=I; h,k,g=data(u,v,w)
    xs={F(0)}|{F(s*int(d),9) for d in sp.divisors(81*h*k) for s in (-1,1)}
    ls=sorted(l for x in xs if sqf(x*(x+h)*(x-k))
              and (l:=(g*g*x-u*w)/(u*v*w))
              and all((z:=1+i*l)>0 and sqf(z) for i in I))
    if ls: nonempty[I]=tuple(map(str,ls))
    for l0 in ls:
        for m in range(1,56//w+1):
            for rev in (0,1):
                l=(-l0/(1+w*l0) if rev else l0)/m
                a,q=l.denominator**2,l.denominator*l.numerator
                for s in range(m*w-56,1):
                    H=[(n,isqrt(a+(s+n)*q)) for n in range(N) if sq(a+(s+n)*q)]
                    tests+=1
                    if best is None or len(H)>best[0]: best=len(H),a+s*q,q,H
                    if len(H)>=13:
                        print("WIN at 57, a,q,index/root list,benchmark",a+s*q,q,H,bench)
                        raise SystemExit
print("benchmark",bench,"nonempty rank-zero slope lists",nonempty,
      "window checks",tests,"best (count,a,q,index/root list)",best,flush=True)

def placements(I):
    w=I[-1]
    for h in range(1,56//w+1):
        for J in sorted({tuple(h*z for z in I),tuple(h*(w-z) for z in I[::-1])}):
            for s in range(N-J[-1]): yield tuple(s+z for z in J)
card=CardEnc.equals(list(range(1,58)),bound=13,top_id=57,encoding=EncType.seqcounter)
so=Solver(name="g4",bootstrap_with=card.clauses+[[1]])
counts=Counter()
for I in sorted(zero|five):
    for J in placements(I):
        so.add_clause([-z-1 for z in J]); counts[len(J)]+=1
assert so.solve()
def read(): return tuple(sorted(x-1 for x in so.get_model() if 1<=x<=N))
def audit(P):
    assert len(P)==13 and P[0]==0 and P[-1]<=56
    assert not any(canon(J) in zero for J in combinations(P,4))
    S={canon(J) for J in combinations(P,5)}
    assert S.isdisjoint(five)
    return S
anchor=(0,1,11,13,20,29,30,37,45,48,51,52,56)
S=audit(anchor)
print("SAT; distinct forbidden four/five placements",dict(counts),"anchor",anchor,
      "unresolved distinct five classes",len(S),"short including all dilates",
      sorted((I for I in S if I[-1]<=18),key=lambda I:(I[-1],I)),flush=True)

# A weighted packing is valid against *every* new five-shape cut,
# including one chosen after seeing all the patterns. Failed calls below
# merely limit the number of examples and never exclude a pattern.
pool=[anchor]; seen={anchor}; rng=Random(6257)
for attempt in range(1000):
    if len(pool)>=180: break
    pos=rng.sample(range(1,57),5)
    neg=rng.sample(sorted(set(range(1,57))-set(pos)),8)
    so.conf_budget(1800)
    if so.solve_limited(assumptions=[n+1 for n in pos]+[-n-1 for n in neg]):
        P=read()
        if P not in seen:
            pool.append(P); seen.add(P)
so.delete()
supports=defaultdict(list)
for j,P in enumerate(pool):
    for I in audit(P): supports[I].append(j)
print("audited SAT patterns in packing pool",len(pool),"different five-shapes occurring",len(supports),flush=True)

# Float LP proposes integer weights only. All claims below are checked
# afresh in integer arithmetic; LP optimality isn't used.
rows=sorted({tuple(row) for row in supports.values() if len(row)>1})
r=[]; c=[]
for i,row in enumerate(rows):
    r.extend([i]*len(row)); c.extend(row)
M=coo_matrix((np.ones(len(r)),(r,c)),shape=(len(rows),len(pool))).tocsr()
res=linprog(-np.ones(len(pool)),A_ub=M,b_ub=np.ones(len(rows)),bounds=(0,1),
            method="highs",options={"time_limit":18})
choices=[[1]*len(pool)]
if res.x is not None:
    choices.extend([[max(0,round(float(z)*m)) for z in res.x] for m in (8,32,128,1024)])
def quality(W):
    peak=max(sum(W[j] for j in row) for row in supports.values())
    return F(sum(W),peak) if peak else F(0)
W=max(choices,key=quality)
def bound(W):
    q=quality(W)
    return -((-q.numerator)//q.denominator)
lb=bound(W)
# Shorten the independently checkable witness list without losing lb.
for j in sorted(range(len(W)),key=lambda j:W[j]):
    if not W[j]: continue
    w0=W[j]; W[j]=0
    if sum(W) and bound(W)>=lb: continue
    W[j]=w0
weighted=[(sum(1<<n for n in p),w) for p,w in zip(pool,W) if w]
total=sum(w for m,w in weighted)
loads=Counter()
for mask,w in weighted:
    P=tuple(n for n in range(57) if mask>>n&1)
    for I in audit(P): loads[I]+=w
worst,peak=loads.most_common(1)[0]
assert lb==(total+peak-1)//peak
print("integer coverage certificate: masks (bit n=index n) and weights",
      [(format(mask,'x'),w) for mask,w in weighted])
print("total weight, max killed by ONE additional five-class at any span, maximizing class, lower bound",
      total,peak,worst,lb)
print("at most",max(v for I,v in loads.items() if I[-1]<=18),
      "weight per additional short class; patterns are NOT arithmetic progressions.")
```
