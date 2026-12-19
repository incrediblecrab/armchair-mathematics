```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from time import monotonic
import sympy as sp
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Close the two-class gap between 232 certified rank-zero fours and
# the 256 explicit positive-rank witnesses among the 490 screened fours.
# First establish whether either outstanding class occurs in a SAT survivor.
def canon(J):
    a=J[0]; g=gcd(*(j-a for j in J[1:]))
    U=tuple((j-a)//g for j in J)
    return min(U,tuple(U[-1]-j for j in U[::-1]))
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def divisors_sf(n):
    D=[1]
    for p,_ in fac(n): D += [p*d for d in D]
    return tuple(D)
def sq(x): return x>=0 and isqrt(x)**2==x
def model(I):
    _,u,v,w=I; h,k=w*(v-u),u*(w-v)
    g=prod(p**(e//2) for p,e in fac(gcd(h,k)))
    return h//g**2,k//g**2,F(u*w,g*g)
def infinite(h,k,x):
    for _ in range(3):
        a,b=x.numerator,x.denominator
        den=4*a*b*(a+h*b)*(a-k*b)
        if not den: return False
        x=F((a*a+h*k*b*b)**2,den)
    return bool(3*x**4+4*(h-k)*x**3-6*h*k*x*x-(h*k)**2)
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
def upper(h,k):
    r=(-h,0,k); ps=[p for p,e in fac(2*h*k*(h+k))]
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

@lru_cache(None)
def oldpoint(h,k):
    for b in range(1,16):
        v=b*b
        for d in divisors_sf(h*k):
            if gcd(b,d)>1: continue
            for m in range(1,isqrt(65000//d)+1):
                if gcd(b,m)>1: continue
                for a in (d*m*m,-d*m*m):
                    y=a*(a+h*v)*(a-k*v)
                    if sq(y) and infinite(h,k,F(a,v)): return True
    return False

four={canon((0,*c)) for c in combinations(range(1,57),3)}
screened={I for I in four if torsion_screen(I)}
analytic={(0,1,31,32),(0,23,31,54),(0,23,24,47),(0,3,37,40),(0,4,41,45),(0,24,29,53)}
zero=analytic|{I for I in screened if upper(*model(I)[:2])==0}
out=sorted(I for I in screened-zero if not oldpoint(*model(I)[:2]))
print("all / screened / certified zero / outstanding",len(four),len(screened),len(zero),out,flush=True)
assert len(zero)==232 and len(out)==2

five={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
      (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
      (0,4,7,10,14),(0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,5,6,7,12),
      (0,5,7,9,14),(0,1,3,7,15),(0,3,8,13,16),(0,7,9,11,18)}
def placements(I):
    w=I[-1]
    for d in range(1,56//w+1):
        for J in sorted({tuple(d*x for x in I),tuple(d*(w-x) for x in I[::-1])}):
            for a in range(57-J[-1]): yield tuple(a+x for x in J)
card=CardEnc.equals(list(range(1,58)),bound=13,top_id=57,encoding=EncType.seqcounter)
with Solver(name="g4",bootstrap_with=card.clauses+[[1]]) as so:
    for I in sorted(zero|five):
        for J in placements(I): so.add_clause([-x-1 for x in J])
    for I in out:
        found=None
        for J in placements(I):
            so.conf_budget(1800)
            if so.solve_limited(assumptions=[x+1 for x in J]):
                found=tuple(sorted(x-1 for x in so.get_model() if 1<=x<=57))
                assert set(J)<=set(found) and len(found)==13
                break
        print("outstanding four, rank upper, containing survivor (not a progression)",
              I,upper(*model(I)[:2]),found,flush=True)

# Search on the original curve AND its three rational 2-isogenous curves.
# A point on a dual model returns to the original via
# x_original=t+(Y/(2X))². Only an explicit infinite-order point counts.
def charts(h,k):
    for t in (0,-h,k):
        v,w=[t-r for r in (-h,0,k) if r!=t]
        a,b=v+w,v*w
        for dual,A,B in ((True,-2*a,a*a-4*b),(False,a,b)):
            g=1
            for p,e in fac(B):
                while e>=4 and A%(g*g*p*p)==0:
                    g*=p; e-=4
            yield t,dual,g,A//g**2,B//g**4

@lru_cache(None)
def residues(M): return frozenset(i*i%M for i in range(M))
def twist_ok(A,B,d):
    c=B//d
    if d<0 and c<0 and (A<=0 or A*A<4*B): return False
    for p,M in ((2,256),(3,243),(5,125),(7,49),(11,121),(13,169)):
        R=residues(M)
        if not (any((d*z**4+A*z*z+c)%M in R for z in range(M)) or
                any((c*z**4+A*z*z+d)%M in R for z in range(0,M,p))): return False
    return True

def masks(A,c,d,M,p,L):
    # For each denominator residue, a bitset of admissible numerator m
    # up to L. Construct a repeated bit pattern by integer multiplication.
    R=residues(M); rep=((1<<(M*((L+M)//M)))-1)//((1<<M)-1)
    clip=(1<<(L+1))-2
    return [clip & (rep*sum(1<<u for u in range(M)
                            if (u%p or v%p) and
                            (d*u**4+A*u*u*v*v+c*v**4)%M in R))
            for v in range(M)]

def seek(I):
    h,k,_=model(I)
    tasks=[]
    for t,dual,g,A,B in charts(h,k):
        for m in divisors_sf(B):
            for d in (m,-m):
                if twist_ok(A,B,d):
                    tasks.append((t,dual,g,A,B,d))
    print("seed",I,"E roots",(-h,0,k),"locally retained chart/twist count",len(tasks),flush=True)
    tested=0; start=monotonic()
    for L,V in ((320,100),(1400,320),(5000,850),(14000,1800)):
        for t,dual,g,A,B,d in tasks:
            if monotonic()-start>91:
                print("point search time cap after exact tests",tested,flush=True)
                return False
            c=B//d
            mods=((2,16),(3,9),(5,5),(7,7),(11,11),(13,13),(17,17),(19,19),
                  (23,23),(29,29),(31,31),(37,37),(41,41),(43,43))
            ms=[(M,masks(A,c,d,M,p,L)) for p,M in mods]
            for v in range(1,V+1):
                ok=(1<<(L+1))-2
                for M,tab in ms:
                    ok &= tab[v%M]
                    if not ok: break
                while ok:
                    bit=ok&-ok; ok-=bit; u=bit.bit_length()-1
                    if gcd(u,v)>1: continue
                    tested+=1
                    z=d*u**4+A*u*u*v*v+c*v**4
                    if not sq(z): continue
                    x=F(d*u*u,v*v); y=F(d*u*isqrt(z),v**3)
                    assert y*y==x*(x*x+A*x+B)
                    X=t+(g*y/(2*x))**2 if dual else t+g*g*x
                    Y2=X*(X+h)*(X-k)
                    assert sq(Y2.numerator) and sq(Y2.denominator)
                    if infinite(h,k,X):
                        Y=F(isqrt(Y2.numerator),isqrt(Y2.denominator))
                        print("CERTIFIED POSITIVE RANK",I,"h,k",h,k,
                              "original x,y",str(X),str(Y),
                              "chart t,dual,scale,A,B,d,u,v",t,dual,g,A,B,d,u,v,
                              "exact tests",tested,flush=True)
                        return True
        print("completed search bounds",I,L,V,"exact tests cumulative",tested,flush=True)
    return False

solved=[I for I in out if seek(I)]
print("final four-class accounting: certified zero / proved positive / unresolved",
      len(zero),len(four)-len(zero)-len(out)+len(solved),len(out)-len(solved))
print("still unresolved",sorted(set(out)-set(solved)),
      "; positive rank is not a five-hit list or a progression counterexample.")
```
