```python
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from time import monotonic
import numpy as np
import sympy as sp
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

N=57
def sq(n): return n>=0 and isqrt(n)**2==n
def sqf(q): return sq(q.numerator) and sq(q.denominator)
def canon(I):
    a=I[0]; g=gcd(*(i-a for i in I[1:]))
    J=tuple((i-a)//g for i in I)
    return min(J,tuple(J[-1]-x for x in J[::-1]))
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(n).items())
def screen(I):
    _,u,v,w=I
    r=(-v*w,-u*w,-u*v); A=-sum(r); B=sum(s*t for s,t in combinations(r,2))
    X=(u+v+w)**2-4*A; Y=-8*u*v*w-(u+v+w)*X
    return (not Y or any((3*X*X+8*A*X+16*B)**2==(16*A+8*X+T)*Y*Y
                         for T in (4*X,*(16*t for t in r))))
def curve(I):
    _,u,v,w=I
    h=w*(v-u); k=u*(w-v)
    g=prod(p**(e//2) for p,e in fac(gcd(h,k)))
    return h//g**2,k//g**2,g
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

four={canon((0,*c)) for c in combinations(range(1,57),3)}
U={I:upper(*curve(I)[:2]) for I in four if screen(I)}
known={I for I,d in U.items() if not d}
five={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
      (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
      (0,4,7,10,14),(0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,5,6,7,12),
      (0,5,7,9,14),(0,1,3,7,15),(0,3,8,13,16),(0,7,9,11,18)}
def placements(I):
    w=I[-1]
    for h in range(1,56//w+1):
        for J in {tuple(h*x for x in I),tuple(h*(w-x) for x in I[::-1])}:
            for s in range(N-J[-1]):
                yield tuple(s+x for x in J)
def clause(J): return [-x-1 for x in J]
card=CardEnc.equals(list(range(1,58)),bound=13,top_id=57,encoding=EncType.seqcounter)
so=Solver(name="g4",bootstrap_with=card.clauses+[[1]])
for I in sorted(known|five):
    for J in placements(I): so.add_clause(clause(J))
def witness():
    if not so.solve(): return None
    P=tuple(sorted(x-1 for x in so.get_model() if 1<=x<=N))
    assert len(P)==13 and P[0]==0
    return P
P=witness()
print("certified four/five classes, SAT witness after both:",len(known),len(five),P,flush=True)
if P is None: raise SystemExit
model4={canon(J) for J in combinations(P,4)}
print("unresolved torsion-compatible fours in this model by rank upper",
      sorted(Counter(U[I] for I in model4 if I in U).items()),flush=True)
print("short five-index targets",sorted({canon(J) for J in combinations(P,5)
                                        if J[-1]-J[0]<=18},key=lambda I:(I[-1],I)),flush=True)

# Certify analytic rank ZERO on unresolved four-hit curves, not a BSD
# assumption: modularity and the analytic-rank-zero theorem imply rank 0.
# For the actual newform f and its conductor C, f(i/sqrt(C)) != 0 forces
# root number +1 by Fricke. Then L(E,1)=2 sum a_n exp(-2pi*n/sqrt(C))/n.
# Prove both nonvanish for EVERY candidate conductor and Euler factor at 2.
def oddcond(h,k):
    # At odd p the integral model is minimal: the differences of its
    # three roots are not all divisible by p². A single collision is
    # multiplicative, a triple collision additive. Wild inertia is
    # trivial at odd p because full rational E[2] gives pro-2 inertia.
    return prod(p**(2 if h%p==k%p==0 else 1)
                for p,e in fac(h*k*(h+k)) if p!=2)

def coefficients_odd(h,k,L):
    # Direct point counts, including the singular cubic at bad odd p;
    # then use good/bad prime-power recurrence and multiplicativity.
    spf=list(range(L+1))
    for p in range(3,isqrt(L)+1,2):
        if spf[p]==p:
            for n in range(p*p,L+1,2*p):
                if spf[n]==n: spf[n]=p
    a=[0]*(L+1); a[1]=1; bad=h*k*(h+k)
    for n in range(3,L+1,2):
        p=spf[n]
        if p==n:
            x=np.arange(p,dtype=np.int64)
            chi=np.full(p,-1,dtype=np.int8); chi[x*x%p]=1; chi[0]=0
            a[n]=-int(chi[((x*((x+h)%p)%p)*((x-k)%p))%p].sum())
        else:
            m=n//p
            a[n]=a[p]*a[m]-(p*a[m//p] if m%p==0 and bad%p else 0)
    return a

SCALE=1<<88
def qinterval(C):
    # The displayed pi has error < 1e-60. Decimal sqrt and exp are
    # correctly rounded; at 80 digits the total error here is < 1e-58,
    # vastly less than one unit of the fixed-point scale 2^88.
    with localcontext() as ctx:
        ctx.prec=80
        pi=Decimal("3.141592653589793238462643383279502884197169399375105820974944592")
        z=int((-2*pi/Decimal(C).sqrt()).exp()*SCALE)
    return z-2,z+2
def horner(lo,hi,ql,qh):
    return (lo*(ql if lo>=0 else qh)//SCALE,
            -((-hi)*(qh if hi>=0 else ql)//SCALE))
def central(C,e,a2,odd):
    s=isqrt(C)+1; L=6*s
    assert L<len(odd)
    ql,qh=qinterval(C)
    a=[0]*(L+1)
    f0=f1=b0=b1=0
    for n in range(1,L+1):
        if n&1: a[n]=odd[n]
        else:
            a[n]=a2*a[n//2]-(2*a[n//4] if e==0 and n%4==0 else 0)
    for n in range(L,0,-1):
        z=a[n]*SCALE
        f0,f1=horner(f0+z,f1+z,ql,qh)
        b0,b1=horner(b0+z//n,b1-((-z)//n),ql,qh)
    # |a_n|<=d(n)sqrt(n)<=2n; q^L < exp(-36) < 2^-48;
    # 1/(1-q) <= 1+sqrt(C)/(2pi) <= s+1. Common absolute tail bound.
    tail=1+((2*(L+1)*(s+1)+2*(s+1)**2)*SCALE>>48)
    return (f0-tail,f1+tail),(b0-tail,b1+tail)
def margin(iv):
    a,b=iv
    return max(a,-b,0)
def analytic(h,k):
    D=oddcond(h,k)
    L=6*(isqrt(D*256)+1)
    a=coefficients_odd(h,k,L)
    record=[]
    # Universal conductor exponent bound v_2(C)<=8. Good at 2 gives
    # |a_2|<=2; multiplicative gives +/-1; additive gives a_2=0.
    for e in range(9):
        for a2 in (range(-2,3) if not e else (-1,1) if e==1 else (0,)):
            aiv,biv=central(D<<e,e,a2,a)
            record.append((e,a2,margin(aiv),margin(biv)))
    return D,L,record

def slopes(I):
    _,u,v,w=I; h,k,g=curve(I)
    # On a rank-zero model all abscissae are torsion. For x!=0 both
    # 9*x and 9*(-hk)/x are integers by translation and Nagell-Lutz.
    xs={F(0)}|{F(sign*int(d),9) for d in sp.divisors(81*h*k) for sign in (-1,1)}
    return sorted(l for x in xs if sqf(x*(x+h)*(x-k))
                  and (l:=(x*g*g-u*w)/(u*v*w)) and
                  all(1+j*l>0 and sqf(1+j*l) for j in I))
bench=[(n,isqrt(1+24*n)) for n in range(N) if sq(1+24*n)]
assert len(bench)==12
tests=0; best=None; extra=set(); start=monotonic()
targets=sorted({curve(I)[:2] for I in U if U[I]==2},
               key=lambda E:(not any(I in model4 and curve(I)[:2]==E for I in U),
                             oddcond(*E),E))
print("distinct rank-upper-two curves to try",len(targets),flush=True)
for h,k in targets:
    D=oddcond(h,k); L=6*(isqrt(D*256)+1)
    if monotonic()-start>190 or L>95000: continue
    D,L,R=analytic(h,k)
    unresolved=[(e,a2) for e,a2,f,b in R if min(f,b)==0]
    group=sorted(I for I in U if curve(I)[:2]==(h,k))
    if unresolved:
        print("not certified",group,"possible central vanishing at (v2C,a2)",unresolved,flush=True)
        continue
    print("RANK ZERO",group,"E",h,k,"odd conductor",D,"max truncation",L,
          "cases",len(R),"min absolute lower bounds for f and half-L, units 2^-88",
          min(z[2] for z in R),min(z[3] for z in R),flush=True)
    for I in group:
        ls=slopes(I); w=I[-1]
        print("complete nonconstant slopes",I,tuple(map(str,ls)),flush=True)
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
                            print("WIN at 57, a,q,index/root list, benchmark",a+s*q,q,H,bench)
                            raise SystemExit
        extra.add(I)
        for J in placements(I): so.add_clause(clause(J))
Q=witness()
print("new classes",len(extra),"window checks",tests,"best",best,
      "old witness killed by",[J for J in combinations(P,4) if canon(J) in extra])
print("survivor, not a progression",Q)
if Q:
    print("unresolved short five placements",[(J,canon(J)) for J in combinations(Q,5)
                                               if J[-1]-J[0]<=18][:24])
so.delete()
```
