```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
import sympy as sp

P=(0,8,11,12,22,25,32,41,45,48,50,51,55)
def sq(n): return n>=0 and isqrt(n)**2==n
def sqf(x): return sq(x.numerator) and sq(x.denominator)
def canon(I):
    a=I[0]; g=gcd(*(i-a for i in I))
    J=tuple((i-a)//g for i in I)
    return min(J,tuple(J[-1]-i for i in J[::-1]))
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def model(J):
    i=J[0]; u,v,w=(s-i for s in J[1:])
    r=(-v*w,-u*w,-u*v)
    h,k=r[1]-r[0],r[2]-r[1]
    g=prod(p**(e//2) for p,e in fac(gcd(h,k)))
    return (h//g**2,k//g**2),(i,u*v*w,r[1],g)

# These exact common-curve models already had full 2-descent rank
# upper bound one in turn 6. No generator or coefficient cap is assumed.
Es={(42,28),(4,2),(6,6),(7,5),(4,7),(14,4),(18,10),(20,6),(12,30)}
short4={(0,1,4,9),(0,1,9,16)}
for u,vs in {1:(2,3,4,5,6,8,9,13,15,16),2:(3,7,11,13,15),3:(4,5,7,8,11),
             4:(5,7,9),5:(6,8,11,12,13),6:(11,),7:(8,9),8:(9,)}.items():
    short4.update((0,u,v,u+v) for v in vs)
known={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
       (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18)}
short={canon((0,*c)) for c in combinations(range(1,19),4)}
short={I for I in short-known if not any(canon(J) in short4 for J in combinations(I,4))}
model5={canon(J) for J in combinations(P,5)}

def lift(E,x):
    x=F(x); h,k=E
    z=x*(x+h)*(x-k)
    if sqf(z): return x,F(isqrt(z.numerator),isqrt(z.denominator))
    return None

def add(E,S,T):
    if S is None: return T
    if T is None: return S
    h,k=E; A=h-k; B=-h*k
    x,y=S; u,v=T
    if x==u and y==-v: return None
    m=(3*x*x+2*A*x+B)/(2*y) if x==u else (y-v)/(x-u)
    z=m*m-A-x-u
    return z,m*(x-z)-y

def mult(E,n,S):
    T=None
    while n:
        if n&1: T=add(E,T,S)
        n//=2
        if n: S=add(E,S,S)
    return T

@lru_cache(None)
def tors(E):
    # With all 2-torsion rational the torsion exponent divides 24.
    # For nonzero torsion x, Nagell-Lutz on the short integral model
    # gives 9*x integer. Translating by (0,0) gives 9*B/x integer.
    h,k=E; T={None,(F(0),F(0))}
    for v in sp.divisors(81*h*k):
        for s in (-1,1):
            R=lift(E,F(s*int(v),9))
            if R and mult(E,24,R) is None:
                x,y=R; T.update((R,(x,-y)))
    return tuple(sorted(T,key=lambda R:(R is not None,R)))

def twice_x(E,x):
    if x is None: return None
    h,k=E; a,b=x.numerator,x.denominator
    den=4*a*b*(a+h*b)*(a-k*b)
    return F((a*a+h*k*b*b)**2,den) if den else None
def H(x):
    return 1 if x is None else max(abs(x.numerator),x.denominator)
def clog(n): return (n-1).bit_length()
def ceil(q): return -((-q.numerator)//q.denominator)
@lru_cache(None)
def constants(E):
    h,k=E; A=h-k; B=-h*k
    D=1; U=max((1-B)**2,4*(1+abs(A)-B))
    for p,_ in fac(2*h*k*(h+k)):
        R=[0]; M=1
        while R:
            MM=M*p
            R=[x for r in R for j in range(p) if
               ((x:=r+M*j)**2-B)**2%MM==0 and 4*x*(x*x+A*x+B)%MM==0]
            if R: D*=p
            M=MM
    return D,U
@lru_cache(None)
def height_interval(E,x,depth):
    # Hhat = lim 4^-n log_2 H(x(2^n P)); quadratic on the free group.
    D,U=constants(E)
    for j in range(depth): x=twice_x(E,x)
    v=H(x)
    return (F(3*(v.bit_length()-1)-clog(D),3*4**depth),
            F(3*clog(v)+clog(U),3*4**depth))

def small_points(E,cap):
    h,k=E; ds=[1]
    for p,_ in fac(h*k): ds += [p*d for d in ds]
    for d in ds:
        for j in range(1,isqrt(cap//d)+1):
            for a in (d*j*j,-d*j*j):
                for v in range(1,isqrt(cap)+1):
                    if gcd(a,v)!=1: continue
                    b=v*v; y=a*(a+h*b)*(a-k*b)
                    if sq(y): yield (F(a,b),F(isqrt(y),v**3))

@lru_cache(None)
def generator(E,x0):
    T=tors(E)
    R0=lift(E,x0)
    if R0 is None or R0 in T:
        R0=next((R for R in small_points(E,512) if R not in T),None)
    if R0 is None: return None
    D,U=constants(E)
    upper=height_interval(E,R0[0],3)[1]
    # If R0 is not primitive mod torsion, a generator has Hhat<=upper/4
    # and thus naive H<=cap. Otherwise R0 itself already suffices.
    cap=1<<ceil(upper/4+F(clog(D),3))
    if cap>100000: return None
    pool={R0}|{R for R in small_points(E,cap) if R not in T}
    for depth in (3,4,5):
        lo=min(height_interval(E,R[0],depth)[0] for R in pool)
        G=min(pool,key=lambda R:(height_interval(E,R[0],depth)[1],R))
        low,hi=height_interval(E,G[0],depth)
        if lo>0 and hi<4*lo:
            return G,low,cap,len(pool)
    return None

def mat(m):
    i,d,r,g=m
    return d-r*i,-r,g*g*i,g*g
def link(m1,m2):
    a,b,c,d=mat(m2); e,f,g,h=mat(m1)
    M=(a*h-b*g,-a*f+b*e,c*h-d*g,-c*f+d*e)
    v=gcd(*M)
    return tuple(z//v for z in M)

X=sp.symbols('X')
def equal_xs(E,M):
    # Equal absolute free coefficients imply Q=+/-P+T. Eliminate y(P)
    # exactly in x(Q)=x(+/-P+T), using y(P)^2=F_E(x(P)).
    a,b,c,d=M; L=a*X+b; K=c*X+d
    h,k=E; A=h-k; B=-h*k; cubic=X*(X+h)*(X-k)
    out=set(); tried=set()
    for T in tors(E):
        if T is None:
            poly=L-K*X
        else:
            t,y=T
            if t in tried: continue
            tried.add(t)
            if not y:
                poly=(L-t*K)*(X-t)-K*(3*t*t+2*A*t+B)
            else:
                poly=((L+K*(A+X+t))*(X-t)**2-K*(cubic+y*y))**2-4*K**2*y*y*cubic
        f=sp.Poly(poly,X,domain=sp.QQ)
        assert not f.is_zero, (E,M,T)
        for z in sp.polys.polytools.ground_roots(f):
            out.add(F(int(z.p),int(z.q)))
    return out

def solve(I,E,m1,m2):
    i,d,r,g=m1; M=link(m1,m2); a,b,c,e=M
    info=generator(E,F(-r,g*g))
    if info is None: return None
    G,low,cap,npoints=info
    D,U=constants(E)
    norm=max(abs(a)+abs(b),abs(c)+abs(e),abs(e)+abs(b),abs(c)+abs(a))
    C=clog(norm)+F(clog(D)+clog(U),3)
    # Unequal |m|,|n| give (2*max(|m|,|n|)-1)*Hhat(G)
    # <= |Hhat(P)-Hhat(Q)| <= C (Mobius height bound in both directions).
    bound=(C/low+1)/2
    Rmax=bound.numerator//bound.denominator
    xs=equal_xs(E,M); equal_count=len(xs)
    R=None
    for j in range(Rmax+1):
        for T in tors(E):
            W=add(E,R,T)
            if W: xs.add(W[0])
        R=add(E,R,G)
    S=set()
    for x in xs:
        z=x*g*g+r
        if d-i*z:
            l=z/(d-i*z)
            if l and all((v:=1+j*l)>0 and sqf(v) for j in I): S.add(l)
    return tuple(sorted(S)),(M,G,cap,npoints,low,C,Rmax,len(tors(E)),equal_count,len(xs))

done={}
for I in sorted(short|model5,key=lambda I:(I not in model5,I[-1],I)):
    curves={}
    for J in combinations(I,4):
        E,m=model(J)
        if E in Es: curves.setdefault(E,[]).append((J,m))
    for E,T in curves.items():
        if len(T)<2: continue
        (J1,m1),(J2,m2)=T[:2]
        result=solve(I,E,m1,m2)
        if result is None: continue
        S,proof=result; done[I]=S
        print("COMPLETE",I,"quotients",J1,J2,"E",E,
              "link,generator,search cap,pool,lower height,C,max unequal coeff,torsion size,equal roots,total x",proof,
              "nonconstant slopes",tuple(map(str,S)),flush=True)
        break

print("resolved short / prior model",len(short&done.keys()),len(model5&done.keys()))
print("prior model placements killed",[(J,canon(J)) for J in combinations(P,5) if canon(J) in done])
bench=[(n,isqrt(1+24*n)) for n in range(57) if sq(1+24*n)]
assert len(bench)==12
tests=0; best=None
for I,S in done.items():
    w=I[-1]
    for l0 in S:
        for h in range(1,56//w+1):
            for rev in (0,1):
                l=(-l0/(1+w*l0) if rev else l0)/h
                a,q=l.denominator**2,l.denominator*l.numerator
                for s in range(h*w-56,1):
                    hits=[(n,isqrt(a+(s+n)*q)) for n in range(57) if sq(a+(s+n)*q)]
                    tests+=1
                    if best is None or len(hits)>best[0]: best=len(hits),I,a+s*q,q,hits
                    if len(hits)>=13:
                        print("WIN at N=57: a,q,indices and roots,benchmark",a+s*q,q,hits,bench)
                        raise SystemExit
print("exact window tests, best",tests,best)
```
