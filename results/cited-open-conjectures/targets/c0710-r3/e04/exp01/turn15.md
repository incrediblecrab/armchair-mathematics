```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
import sympy as sp
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Survey all spans, including a new way to finish a five-hit list:
# if two four-hit quotients are cyclically 4-isogenous and have rank one,
# compare [2]P with phi(Q). Their x-coordinates have the SAME degree four
# in the seed slope, so the bounded-height-difference argument applies.
N=57
def canon(J):
    a=J[0]; g=gcd(*(z-a for z in J[1:]))
    U=tuple((z-a)//g for z in J)
    return min(U,tuple(U[-1]-z for z in U[::-1]))
def sq(x): return x>=0 and isqrt(x)**2==x
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(n).items())
@lru_cache(None)
def curve(u,v,w):
    h=w*(v-u); k=u*(w-v)
    g=prod(p**(e//2) for p,e in fac(gcd(h,k)))
    return h//g**2,k//g**2,g
def data(J):
    i=J[0]; u,v,w=(s-i for s in J[1:])
    h,k,g=curve(u,v,w)
    # x=(uvw*l/(1+i*l)+uw)/g² on E:y²=x(x+h)(x-k).
    return (h,k),(i,u*v*w,u*w,g)
def torsion_screen(I):
    _,u,v,w=I
    r=(-v*w,-u*w,-u*v); A=-sum(r); B=sum(s*t for s,t in combinations(r,2))
    X=(u+v+w)**2-4*A; Y=-8*u*v*w-(u+v+w)*X
    return (not Y or any((3*X*X+8*A*X+16*B)**2==(16*A+8*X+T)*Y*Y
                         for T in (4*X,*(16*t for t in r))))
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
zero=analytic|{I for I in four if torsion_screen(I) and not upper(data(I)[0])}
assert len(zero)==232
zeroE={data(I)[0] for I in zero}
known={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
       (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
       (0,4,7,10,14),(0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,5,6,7,12),
       (0,5,7,9,14),(0,1,3,7,15),(0,3,8,13,16),(0,7,9,11,18),
       (0,2,4,5,8),(0,2,12,20,27),(0,2,23,32,48),(0,20,24,27,56),(0,7,13,31,52),
       (0,1,2,5,8),(0,1,4,10,12),(0,2,3,6,12),(0,3,6,8,15),(0,1,2,10,18),
       (0,2,9,10,18),(0,3,8,12,18),(0,4,8,13,18),(0,5,9,10,18)}
assert len(known)==34
@lru_cache(None)
def paths(E):
    # Quotient by (r,0): for Z=x-r, X'=Z+a+b/Z and
    # E':Y²=X'(X'²-2aX'+a²-4b). Choose a NON-dual rational
    # kernel on E' for a cyclic degree-four isogeny.
    h,k=E; R=(-h,0,k); out={}
    for r in R:
        s,t=[r-u for u in R if r!=u]
        a,b=s+t,s*t
        if not sq(b): continue
        R1=(0,a-2*isqrt(b),a+2*isqrt(b))
        for r1 in R1[1:]:
            s,t=[r1-u for u in R1 if r1!=u]
            aa,bb=s+t,s*t
            if not sq(bb): continue
            R2=sorted((0,aa-2*isqrt(bb),aa+2*isqrt(bb)))
            H,K=R2[1]-R2[0],R2[2]-R2[1]
            G=prod(p**(e//2) for p,e in fac(gcd(H,K)))
            E2=(H//G**2,K//G**2)
            out[E2]=(r,a,b,r1,aa,bb,R2[1],G)
    return out

def placements(I):
    w=I[-1]
    for h in range(1,56//w+1):
        for J in sorted({tuple(h*z for z in I),tuple(h*(w-z) for z in I[::-1])}):
            for s in range(N-J[-1]): yield tuple(s+z for z in J)
def veto(so,I):
    for J in placements(I): so.add_clause([-z-1 for z in J])
def model(so,ass=()):
    if not so.solve(assumptions=ass): return None
    P=tuple(sorted(x-1 for x in so.get_model() if 1<=x<=N))
    assert len(P)==13 and P[0]==0
    return P
card=CardEnc.equals(list(range(1,58)),bound=13,top_id=57,encoding=EncType.seqcounter)
so=Solver(name="g4",bootstrap_with=card.clauses+[[1]])
for I in sorted(zero|known): veto(so,I)
P=model(so)
print("SAT with all 232 four-class and 34 five-class verified cuts",P,flush=True)
if not P: raise SystemExit
prior=[P,
 (0,10,11,12,23,26,30,37,41,45,48,50,51),
 (0,2,5,11,19,23,26,36,45,48,54,55,56),
 (0,4,5,14,22,27,30,36,48,50,53,55,56),
 (0,3,5,7,22,25,26,27,41,49,51,55,56),
 (0,3,5,10,19,25,26,29,44,48,54,55,56),
 (0,1,2,15,19,22,25,35,44,48,51,54,56)]
prior=[p for p in dict.fromkeys(prior) if not any(canon(J) in known for J in combinations(p,5))
       and not any(canon(J) in zero for J in combinations(p,4))]
inc=defaultdict(set)
for n,p in enumerate(prior):
    for J in combinations(p,5): inc[canon(J)].add(n)

# Prioritize seeds with an actual, exactly checked nonconstant solution;
# do not use this sample to exclude any slopes or to make a negative cut.
real=defaultdict(set)
for a,q in ((1,24),(1,120),(49,120),(1,1),(1,8),(1,12),(1,48)):
    hits=[j for j in range(57) if sq(a+j*q)]
    for J in combinations(hits,5):
        h=gcd(*(j-J[0] for j in J)); V=tuple((j-J[0])//h for j in J)
        I=canon(J); l=F(q*h,a+J[0]*q)
        if I!=V: l=-l/(1+V[-1]*l)
        assert all((z:=1+j*l)>0 and sq(z.numerator) and sq(z.denominator) for j in I)
        real[I].add(l)

census=Counter(); candidates={}; examples=defaultdict(list)
for c in combinations(range(1,57),4):
    if gcd(*c)!=1: continue
    I=(0,*c)
    if I>tuple(I[-1]-x for x in I[::-1]): continue
    census["canonical fives"]+=1
    if I in known: continue
    J=list(combinations(I,4)); E=[data(j)[0] for j in J]
    if any(e in zeroE for e in E): continue
    census["not cut internally"]+=1
    opts=[]
    for s,r in combinations(range(5),2):
        es,er=E[s],E[r]
        if es==er: degree=1
        elif er in paths(es): degree=4
        else: continue
        rank=min(upper(es),upper(er))
        census[("pair",degree,rank)]+=1
        if rank==1:
            opts.append((degree,s,r,es,er))
    if not opts: continue
    candidates[I]=min(opts)
    cat=min(z[0] for z in opts)
    for region,flag in (("all",True),("short",I[-1]<=18),("in survivors",I in inc),("realized",I in real)):
        if flag: census[(region,cat)]+=1
    if I in inc or I in real:
        for deg,s,r,es,er in opts:
            if len(examples[deg])<2000:
                examples[deg].append((I,J[s],J[r],es,er))
print("global census by normalized five-shape, including cyclic four-isogenies",
      sorted(census.items(),key=lambda z:str(z[0])),flush=True)
for n,p in enumerate(prior):
    targets={I for I in candidates if n in inc.get(I,())}
    print("live model",n,p,"direct / new isogeny-only / known-nonempty target counts",
          sum(candidates[I][0]==1 for I in targets),sum(candidates[I][0]==4 for I in targets),
          sum(I in real for I in targets),flush=True)

for deg in (4,1):
    ex=sorted(examples[deg],key=lambda q:(q[0] not in real,q[0] not in inc,
                                          q[0][-1],max(q[3]+q[4]),q[0]))
    print("degree",deg,"best targets (seed, quotient indices, E1,E2, known slopes, live witnesses)",
          [(I,J,K,e1,e2,tuple(map(str,sorted(real.get(I,())))),sorted(inc.get(I,())))
           for I,J,K,e1,e2 in ex[:8]],flush=True)
    # Try to place a known-nonempty target in an actual SAT survivor.
    for I,J,K,e1,e2 in ex:
        if I not in real: break
        p=None
        for W in placements(I):
            so.conf_budget(1800)
            if so.solve_limited(assumptions=[j+1 for j in W]):
                p=tuple(sorted(x-1 for x in so.get_model() if 1<=x<=57)); break
        if p:
            print("PRIORITY seed, placement, SAT witness, quotient maps, exact isogeny chain",
                  I,W,p,(J,data(J)),(K,data(K)),paths(e1).get(e2) if deg==4 else "identity",
                  "known nonconstant slopes (NOT yet exhaustive)",sorted(real[I]),flush=True)
            break

# Coverage diagnostic only: grant success to every pending rank-one
# quotient pair, even though their slope lists have not been exhausted.
# SAT here is a valid witness of insufficiency of this target family.
# UNSAT here would NOT be a proof of Q(57).
for I in sorted(candidates): veto(so,I)
so.conf_budget(180000)
status=so.solve_limited()
print("optimistic coverage test after granting every candidate list:",status,flush=True)
if status:
    W=tuple(sorted(x-1 for x in so.get_model() if 1<=x<=57))
    assert len(W)==13 and W[0]==0
    S={canon(J) for J in combinations(W,5)}
    assert not (S&(known|candidates.keys()))
    print("survives even all proposed quotient-pair cuts:",W)
    print("unresolved short targets including dilates:",
          sorted((I for I in S if I[-1]<=18),key=lambda I:(I[-1],I)))
so.delete()
```
