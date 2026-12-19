```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from time import monotonic
import sympy as sp

# Exhaust the 85 direct rank-one quotient-pair targets from turn 15.
# SAT cuts are made only from complete slope lists, never from a rank
# bound, a point sample, or an optimistic coverage assumption.
start=monotonic()
N=57
live=[
 (0,1,11,13,20,29,30,37,45,48,51,52,56),
 (0,4,10,14,23,26,28,37,45,48,50,51,52),
 (0,10,11,12,23,26,30,37,41,45,48,50,51),
 (0,2,5,11,19,23,26,36,45,48,54,55,56),
 (0,4,5,14,22,27,30,36,48,50,53,55,56),
 (0,3,5,7,22,25,26,27,41,49,51,55,56),
 (0,3,5,10,19,25,26,29,44,48,54,55,56),
 (0,1,2,15,19,22,25,35,44,48,51,54,56)]
known={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
 (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
 (0,4,7,10,14),(0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,5,6,7,12),
 (0,5,7,9,14),(0,1,3,7,15),(0,3,8,13,16),(0,7,9,11,18),
 (0,2,4,5,8),(0,2,12,20,27),(0,2,23,32,48),(0,20,24,27,56),(0,7,13,31,52),
 (0,1,2,5,8),(0,1,4,10,12),(0,2,3,6,12),(0,3,6,8,15),(0,1,2,10,18),
 (0,2,9,10,18),(0,3,8,12,18),(0,4,8,13,18),(0,5,9,10,18)}
def canon(J):
    a=J[0]; g=gcd(*(z-a for z in J))
    U=tuple((z-a)//g for z in J)
    return min(U,tuple(U[-1]-z for z in U[::-1]))
def sq(x): return x>=0 and isqrt(x)**2==x
def sqf(x): return sq(x.numerator) and sq(x.denominator)
def clog(n): return (n-1).bit_length()
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def data(u,v,w):
    h=w*(v-u); k=u*(w-v)
    g=prod(p**(e//2) for p,e in fac(gcd(h,k)))
    return (h//g**2,k//g**2),u*v*w,u*w,g*g
def chart(J):
    i=J[0]; E,d,c,g=data(*(j-i for j in J[1:]))
    return E,(d+c*i,c,g*i,g)
def torsion_screen(I):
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
zero=analytic|{I for I in four if torsion_screen(I) and not upper(chart(I)[0])}
assert len(zero)==232
zeroE={chart(I)[0] for I in zero}
inc=defaultdict(set)
for n,P in enumerate(live):
    for J in combinations(P,5): inc[canon(J)].add(n)
targets={}
for c in combinations(range(1,57),4):
    if gcd(*c)!=1: continue
    I=(0,*c)
    if I>tuple(I[-1]-x for x in I[::-1]) or I in known: continue
    Js=list(combinations(I,4))
    ms=[chart(J) for J in Js]; Es=[e for e,m in ms]
    if len(set(Es))==5 or any(e in zeroE for e in Es): continue
    opts=[(Es[s],ms[s][1],ms[r][1]) for s,r in combinations(range(5),2)
          if Es[s]==Es[r] and upper(Es[s])==1]
    if opts: targets[I]=sorted(opts,key=lambda z:(max(z[0]),sum(z[0])))
print("targets overall / short / in listed live models",len(targets),
      sum(I[-1]<=18 for I in targets),sum(I in inc for I in targets),flush=True)
assert len(targets)==85

def cubic(E,x): return x*(x+E[0])*(x-E[1])
def lift(E,x):
    x=F(x); y=cubic(E,x)
    if sqf(y): return x,F(isqrt(y.numerator),isqrt(y.denominator))
def add(E,P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,v=Q
    if x==u and y==-v: return None
    h,k=E; A=h-k
    m=(3*x*x+2*A*x-h*k)/(2*y) if x==u else (v-y)/(u-x)
    z=m*m-A-x-u
    return z,m*(x-z)-y
def mul(E,n,P):
    T=None
    while n:
        if n&1: T=add(E,T,P)
        n//=2
        if n: P=add(E,P,P)
    return T
def red(P,p):
    if P is None or P[0].denominator%p==0: return None
    return tuple(x.numerator*pow(x.denominator,-1,p)%p for x in P)
def addp(E,P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,v=Q
    if x==u and (y+v)%p==0: return None
    h,k=E; A=h-k
    m=((3*x*x+2*A*x-h*k)*pow(2*y,-1,p) if x==u else (v-y)*pow(u-x,-1,p))%p
    z=(m*m-A-x-u)%p
    return z,(m*(x-z)-y)%p
def mulp(E,n,P,p):
    T=None
    while n:
        if n&1: T=addp(E,T,P,p)
        n//=2
        if n: P=addp(E,P,P,p)
    return T
@lru_cache(None)
def qr(p): return {x*x%p for x in range(p)}
primes=list(map(int,sp.primerange(3,1800)))
@lru_cache(None)
def order(E,p):
    R=qr(p); h,k=E
    return 1+sum(1 if not z else 2 if z in R else 0
                 for x in range(p) for z in (x*(x+h)*(x-k)%p,))
@lru_cache(None)
def tors(E):
    h,k=E; ann=24
    for p in primes:
        if p>53: break
        if p>3 and h*k*(h+k)%p: ann=gcd(ann,order(E,p))
    T={None,(F(0),F(0)),(F(-h),F(0)),(F(k),F(0))}
    if ann!=2 and ann!=4:
        for n in sp.divisors(81*h*k):
            for s in (-1,1):
                P=lift(E,F(s*int(n),9))
                if P and mul(E,ann,P) is None: T.update((P,(P[0],-P[1])))
    # ann=4 is a bound on the GROUP SIZE here if obtained as the gcd
    # of reduction orders. Starting at 24 might instead have truncated
    # a group of order 16 to 8, but never to 4; all orders 8,12,16
    # would force ann divisible by 8,12,8, respectively.
    return tuple(sorted(T,key=str))

@lru_cache(None)
def constants(E):
    h,k=E; B=-h*k; D=1
    for p,_ in fac(2*h*k*(h+k)):
        R=[0]; M=1
        while R:
            MM=M*p
            R=[x for r in R for j in range(p)
               if ((x:=r+M*j)**2-B)**2%MM==0 and 4*cubic(E,x)%MM==0]
            if R: D*=p
            M=MM
    return D,max((1+h*k)**2,4*(1+abs(h-k)+h*k))
@lru_cache(None)
def height(E,x):
    h,k=E; D,U=constants(E)
    for _ in range(4):
        if x is None: break
        a,b=x.numerator,x.denominator
        den=4*a*b*(a+h*b)*(a-k*b)
        x=F((a*a+h*k*b*b)**2,den) if den else None
    H=1 if x is None else max(abs(x.numerator),x.denominator)
    return F(3*(H.bit_length()-1)-clog(D),768),F(3*clog(H)+clog(U),768)
@lru_cache(None)
def universal(E):
    D,_=constants(E); H=[1]*2049; h,k=E; orders=[]
    for p in primes:
        if p>400: break
        if h*k*(h+k)%p==0: continue
        m=order(E,p); orders.append((p,m))
        for n in range(m,len(H),m): H[n]*=p*p
    b,n=max((F(3*(H[n].bit_length()-1)-clog(D),3*n*n),n) for n in range(1,len(H)))
    return b,n,tuple((p,m) for p,m in orders if n%m==0)
X=sp.Symbol("x")
def roots(expr):
    f=sp.Poly(expr,X,domain=sp.QQ)
    assert not f.is_zero
    return {F(int(t.p),int(t.q)) for t in sp.polys.polytools.ground_roots(f)}
gcache={}
def generator(E,hint):
    if E in gcache: return gcache[E]
    h,k=E; T=tors(E)
    pool={lift(E,hint)}
    ds=[1]
    for p,_ in fac(h*k): ds += [p*d for d in ds]
    for d in ds:
        for j in range(1,isqrt(1200//d)+1):
            for s in (-1,1):
                for v in range(1,4):
                    if gcd(d*j,v)==1: pool.add(lift(E,F(s*d*j*j,v*v)))
    pool.discard(None); pool.difference_update(T)
    if not pool: return None
    S=min(pool,key=lambda P:(height(E,P[0])[1],P))
    # Divide by 2 modulo torsion until impossible. The full 2-Kummer
    # criterion at a non-torsion point is that all three differences
    # from the roots are rational squares.
    while True:
        small=[]
        for t in T:
            P=add(E,S,t); x=P[0]
            if all(sqf(x-r) for r in (-h,0,k)):
                for z in roots((X*X+h*k)**2-4*x*cubic(E,X)):
                    R=lift(E,z)
                    if R and add(E,R,R)[0]==x: small.append(R)
                assert small
        if not small: break
        S=min(small,key=lambda P:(height(E,P[0])[1],P))
    low,n,orders=universal(E)
    if low<=0: return None
    lo,hi=height(E,S[0])
    if lo<=0: return None
    b=hi/low; cap=isqrt(b.numerator//b.denominator)
    pending={l:set(T if len(T)%l==0 else (None,)) for l in map(int,sp.primerange(3,cap+1))}
    cert=[]
    for p in primes:
        if not pending: break
        if h*k*(h+k)%p==0: continue
        m=order(E,p)
        for l in list(pending):
            if m%l: continue
            for t in list(pending[l]):
                if mulp(E,m//l,addp(E,red(S,p),red(t,p),p),p) is not None:
                    pending[l].remove(t); cert.append((l,p,m))
            if not pending[l]: del pending[l]
    if pending: return None
    gcache[E]=S,lo,(cap,n,orders,tuple(cert))
    return gcache[E]

def link(m1,m2):
    a,b,c,d=m2; e,f,g,h=m1
    M=a*h-b*g,-a*f+b*e,c*h-d*g,-c*f+d*e
    z=gcd(*M)
    return tuple(x//z for x in M)
def equal(E,M,T):
    a,b,c,d=M; L=a*X+b; K=c*X+d; h,k=E; A=h-k; B=-h*k
    out=set(); tried=set()
    for P in T:
        if P is None: f=L-K*X
        else:
            t,y=P
            if t in tried: continue
            tried.add(t); out.add(t)
            if not y: f=(L-t*K)*(X-t)-K*(3*t*t+2*A*t+B)
            else: f=((L+K*(A+X+t))*(X-t)**2-K*(cubic(E,X)+y*y))**2-4*K**2*y*y*cubic(E,X)
        if sp.Poly(f,X).is_zero: return None
        out.update(roots(f))
    return out
def solve(I,E,m1,m2):
    a,b,c,d=m1
    info=generator(E,F(b,d))
    if not info: return None
    G,low,proof=info
    M=link(m1,m2); u,v,w,z=M; D,U=constants(E)
    C=clog(max(abs(u)+abs(v),abs(w)+abs(z),abs(z)+abs(v),abs(w)+abs(u)))+F(clog(D)+clog(U),3)
    r=(C/low+1)/2; nmax=r.numerator//r.denominator
    if nmax>1500: return None
    T=tors(E); xs=equal(E,M,T)
    if xs is None: return None
    eq=len(xs); h,k=E
    candidates={(n,j) for n in range(nmax+1) for j in range(len(T))}
    for p in primes:
        if p>180 or not candidates: break
        if h*k*(h+k)*(a*d-b*c)%p==0: continue
        R=qr(p)
        # At lambda=infinity in reduction retain its image
        # unconditionally: a square-normalized rational slope can have a pole.
        images={a*pow(c,-1,p)%p if c%p else None}
        for l in range(p):
            if all((1+j*l)%p in R for j in I):
                Y=(c*l+d)%p
                images.add((a*l+b)*pow(Y,-1,p)%p if Y else None)
        gp=red(G,p); ts=[red(P,p) for P in T]; keep=set()
        for n,j in candidates:
            P=addp(E,mulp(E,n,gp,p),ts[j],p)
            if (P[0] if P is not None else None) in images: keep.add((n,j))
        candidates=keep
    for n,j in candidates:
        P=add(E,mul(E,n,G),T[j])
        if P: xs.add(P[0])
    slopes=set()
    for x in xs:
        if c*x==a: continue
        l=(b-d*x)/(c*x-a)
        if l and all((v:=1+j*l)>0 and sqf(v) for j in I): slopes.add(l)
    return tuple(sorted(slopes)),(E,M,G,proof[0],low,C,nmax,eq,len(candidates),len(xs))

bench=[(n,isqrt(1+24*n)) for n in range(N) if sq(1+24*n)]
assert len(bench)==12
done={}; failed=[]; hist=Counter(); windows=0; best=None; sample=False
for I in sorted(targets,key=lambda I:(I not in inc,I[-1]>18,I[-1],I)):
    if monotonic()-start>245: break
    for E,m1,m2 in targets[I]:
        result=solve(I,E,m1,m2)
        if result is None: continue
        ls,proof=result; done[I]=ls; hist[len(ls)]+=1
        if I in inc or I[-1]<=18 or ls:
            print("COMPLETE",I,"live",sorted(inc.get(I,())),"rank-one certificate",proof,
                  "nonconstant slopes",tuple(map(str,ls)),flush=True)
        if not sample:
            print("sample generator index certificate (cap,n,denominator primes and orders,odd saturation primes)",
                  gcache[E][2],flush=True); sample=True
        for l0 in ls:
            for g in range(1,56//I[-1]+1):
                for rev in (0,1):
                    l=(-l0/(1+I[-1]*l0) if rev else l0)/g
                    a,q=l.denominator**2,l.denominator*l.numerator
                    for s in range(g*I[-1]-56,1):
                        H=[(n,isqrt(a+(s+n)*q)) for n in range(N) if sq(a+(s+n)*q)]
                        windows+=1
                        if best is None or len(H)>best[0]: best=len(H),I,a+s*q,q,H
                        if len(H)>=13:
                            print("WIN at 57, a,q,index/root list, benchmark",a+s*q,q,H,bench)
                            raise SystemExit
        break
    else: failed.append(I)
print("new complete classes, slope-list size histogram, distinct certified generators",
      len(done),dict(hist),len(gcache))
print("unfinished quotient-pair targets",sorted(targets.keys()-done.keys()))
print("exact window tests, best",windows,best)
for n,P in enumerate(live):
    hits=[(J,canon(J)) for J in combinations(P,5) if canon(J) in done]
    print("live model",n,"newly excluded placements",hits[:4],"total",len(hits))
print("unexcluded index patterns, NOT progressions:",
      [P for P in live if all(canon(J) not in done for J in combinations(P,5))])
```
