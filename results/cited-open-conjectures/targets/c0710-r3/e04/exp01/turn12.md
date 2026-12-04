```python
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import gcd, isqrt

import sympy as sp

# Complete the shortest turn-11 target that occurs in a surviving model.
I = (0, 2, 4, 5, 8)
base = (2, 5, 8)
Q = ((1,4,-6), (3,-4,-2), (1,0,2), (3,-8,6))
A,B = -4,-20
t = sp.symbols("t")
def poly(q): return q[0]*t*t+q[1]*t+q[2]
def sq(n): return n>=0 and isqrt(n)**2==n
def sqf(q): return sq(q.numerator) and sq(q.denominator)
def clog(n): return (n-1).bit_length()
def ceil(z): return -((-z.numerator)//z.denominator)
def sf(n):
    return (-1 if n<0 else 1)*int(sp.prod(p for p,e in sp.factorint(abs(n)).items() if e%2))
def signed_divs(n):
    D=[1]
    for p in sp.factorint(abs(n)): D += [int(p)*d for d in D]
    return [s*d for d in D for s in (-1,1)]
def discr(f): return f[1]**2-4*f[0]*f[2]

D=3*t*t-6
K=4*t*(t-1)*(6-3*t)
for z,(i,j) in zip((0,4),((0,1),(2,3))):
    assert sp.expand(D**2+(z-2)*K-3*poly(Q[i])*poly(Q[j]))==0
resultants=[int(sp.resultant(poly(Q[i]),poly(Q[i+1]),t)) for i in (0,2)]
twists=set(product(*(signed_divs(3*r) for r in resultants)))
for p,M in ((2,256),(3,243),(5,125),(7,49),(11,121),(13,169),(17,17),(19,19),(23,23),(29,29),(31,31)):
    R={x*x%M for x in range(M)}
    good=set()
    for u,v in [(s,1) for s in range(M)]+[(1,s) for s in range(0,M,p)]:
        vals=[((a*u+b*v)*u+c*v*v)%M for a,b,c in Q]
        good.update((d,e) for d,e in twists if
                    all(z*c%M in R for z,c in zip(vals,(d,sf(3*d),e,sf(3*e)))))
    twists &= good
print("seed, base, resultants, locally surviving twists",I,base,resultants,sorted(twists))

def image_bound(A,B):
    tests=[]
    for p in sp.factorint(abs(2*B*(A*A-4*B))):
        M=p=int(p)
        while M<=1024:
            R={z*z%M for z in range(M)}
            tests.append((M,p,R))
            M*=p
    out=[]
    for d in signed_divs(B):
        c=B//d
        if d<0 and c<0 and (A<=0 or A*A<4*B): continue
        if all(any((d*z**4+A*z*z+c)%M in R for z in range(M)) or
               any((c*z**4+A*z*z+d)%M in R for z in range(0,M,p))
               for M,p,R in tests):
            out.append(d)
    return sorted(out)
L=image_bound(A,B); R=image_bound(-2*A,A*A-4*B)
print("2-isogeny image bounds",L,R)
assert len(L)*len(R)==8

def cubic(x): return x*(x*x+A*x+B)
def lift(x):
    x=F(x); z=cubic(x)
    return (x,F(isqrt(z.numerator),isqrt(z.denominator))) if sqf(z) else None
def add(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,v=Q
    if x==u and y==-v: return None
    m=(3*x*x+2*A*x+B)/(2*y) if x==u else (y-v)/(x-u)
    z=m*m-A-x-u
    return z,m*(x-z)-y
def mult(n,P):
    Q=None
    while n:
        if n&1: Q=add(P,Q)
        n//=2
        if n: P=add(P,P)
    return Q

# Mazur with rational 2-torsion gives exponent dividing 120.
# Nagell-Lutz on the short integral model gives 9x and 9B/x integral.
tors={None,(F(0),F(0))}
for d in sp.divisors(81*abs(B)):
    for s in (-1,1):
        P=lift(F(s*int(d),9))
        if P and mult(120,P) is None:
            tors.update((P,(P[0],-P[1])))
S=lift(-2)
assert S and S not in tors
print("torsion, known infinite-order point",sorted(tors,key=str),S)

# Exact doubling height bounds (base 2). The homogeneous numerator
# (a²-B b²)² is at least max(|a|,b)^4 since B=-20.
Ddup=1; bad=[]
for p in sp.factorint(abs(2*B*(A*A-4*B))):
    p=int(p); roots=[0]; M=1; depth=0
    while roots:
        MM=M*p
        roots=[x for r in roots for j in range(p) if
               ((x:=r+M*j)**2-B)**2%MM==0 and 4*cubic(x)%MM==0]
        if roots: depth+=1
        M=MM
    Ddup*=p**depth; bad.append((p,depth))
Udup=max((1+abs(B))**2,4*(1+abs(A)+abs(B)))
def height(x,depth):
    for _ in range(depth):
        if x is None: break
        a,b=x.numerator,x.denominator
        num=(a*a-B*b*b)**2
        den=4*a*b*(a*a+A*a*b+B*b*b)
        x=F(num,den) if den else None
    H=1 if x is None else max(abs(x.numerator),x.denominator)
    return (F(3*(H.bit_length()-1)-clog(Ddup),3*4**depth),
            F(3*clog(H)+clog(Udup),3*4**depth))
cap=1<<ceil(height(S[0],4)[1]/4+F(clog(Ddup),3))
pool={S}
for b in range(1,isqrt(cap)+1):
    for a in range(-cap,cap+1):
        if gcd(a,b)==1:
            P=lift(F(a,b*b))
            if P and P not in tors: pool.add(P)
# If S is not primitive, a generator has at most one fourth its
# canonical height and occurs in this exhaustive pool up to sign.
for depth in (3,4,5,6):
    low=min(height(P[0],depth)[0] for P in pool)
    G=min(pool,key=lambda P:(height(P[0],depth)[1],P))
    if low>0 and height(G[0],depth)[1]<4*low: break
else: raise ArithmeticError("generator not certified")
low=height(G[0],depth)[0]
print("duplication gcd caps, D,U; generator search cap, pool, generator, height interval",
      bad,Ddup,Udup,cap,len(pool),G,height(G[0],depth))

def coeffs(v,q): return tuple(v*x for x in q)
def map_sizes(p,q):
    # For primitive (u,v), H(t)^2/lower <= H(p/q) <= upper*H(t)^2.
    # The Sylvester matrix sends the four cubic monomials to
    # (up,vp,uq,vq). Hence gcd(p,q) divides its determinant, while
    # its adjugate bounds the archimedean inverse; the determinant cancels.
    M=sp.Matrix([(*p,0),(0,*p),(*q,0),(0,*q)])
    assert M.det()
    adj=M.adjugate()
    return (max(sum(map(abs,p)),sum(map(abs,q))),
            int(max(sum(abs(adj[i,j]) for j in range(4)) for i in range(4))))
def inverse_x(p,q,x):
    a,b,c=[x.denominator*u-x.numerator*v for u,v in zip(p,q)]
    if not a:
        assert b or c
        return {F(-c,b)} if b else set()
    d=b*b-4*a*c
    return {F(-b+s*isqrt(d),2*a) for s in (-1,1)} if sq(d) else set()
def same_coefficient(m1,m2):
    # If |n1|=|n2| on the free quotient, P2=+/-P1+T.
    x=poly(m1[0])/poly(m1[1]); z=poly(m2[0])/poly(m2[1])
    ts=set()
    for T in tors:
        if T is None:
            expr=z-x
        else:
            u,y=T
            ts.update(inverse_x(*m1,u))  # Include exceptional addition fibers.
            if y==0:
                expr=(z-u)*(x-u)-(3*u*u+2*A*u+B)
            else:
                expr=((z+A+x+u)*(x-u)**2-cubic(x)-y*y)**2-4*cubic(x)*y*y
        f=sp.Poly(sp.cancel(expr).as_numer_denom()[0],t,domain=sp.QQ)
        assert not f.is_zero, "dependent maps cannot supply a height argument"
        ts.update(F(int(h.p),int(h.q)) for h in sp.polys.polytools.ground_roots(f))
    return ts
def maps(tw):
    s=(tw[0],sf(3*tw[0]),tw[1],sf(3*tw[1]))
    ms=[]
    for i,j in combinations(range(4),2):
        f,g=Q[i],Q[j]; d=sf(s[i]*s[j])
        h=f[1]*g[1]-2*f[0]*g[2]-2*f[2]*g[0]
        if -2*d*h==4*A and d*d*discr(f)*discr(g)==16*B:
            assert d*discr(g)%4==0
            ms.append((coeffs(d*discr(g)//4,f),g))
    assert len(ms)>=2
    return tuple(ms[:2])
def seed_slope(t0):
    den=3*t0*t0-6
    if not den: return None
    h=4*t0*(t0-1)*(6-3*t0)/den**2
    if h and all((v:=1+(j-2)*h)>0 and sqf(v) for j in I):
        return h/(1-2*h)
    return None

all_slopes=set()
for m1,m2 in sorted({maps(tw) for tw in twists}):
    U1,L1=map_sizes(*m1); U2,L2=map_sizes(*m2)
    C=clog(max(U1*L2,U2*L1))+F(clog(Ddup)+clog(Udup),3)
    # Unequal |n1|,|n2| imply (2*max(|n1|,|n2|)-1)*hhat(G) <= C.
    z=(C/low+1)/2; nmax=z.numerator//z.denominator
    ts=same_coefficient(m1,m2); eq=len(ts)
    P=None
    for _ in range(nmax+1):
        for T in tors:
            W=add(P,T)
            if W: ts.update(inverse_x(*m1,W[0]))
        P=add(P,G)
    S={s for t0 in ts if (s:=seed_slope(t0)) is not None}
    all_slopes |= S
    print("twists, map pair, height bound C, max unequal coefficient, equal/all t counts, slopes",
          [tw for tw in sorted(twists) if maps(tw)==(m1,m2)],(m1,m2),C,nmax,eq,len(ts),
          tuple(map(str,sorted(S))))
print("COMPLETE nonzero slopes with positive seed terms",I,tuple(map(str,sorted(all_slopes))))

bench=[(n,isqrt(1+24*n)) for n in range(57) if sq(1+24*n)]
assert len(bench)==12
tests=0; best=None; w=I[-1]
for l0,h,rev in product(sorted(all_slopes),range(1,56//w+1),(0,1)):
    l=(-l0/(1+w*l0) if rev else l0)/h
    a,q=l.denominator**2,l.denominator*l.numerator
    for s in range(h*w-56,1):
        H=[(n,isqrt(a+(s+n)*q)) for n in range(57) if sq(a+(s+n)*q)]
        tests+=1
        if best is None or len(H)>best[0]: best=len(H),a+s*q,q,H
        if len(H)>=13:
            print("WIN at N=57, a,q,indices and roots,benchmark",a+s*q,q,H,bench)
            raise SystemExit
model=(0,4,5,13,21,28,32,33,43,47,51,53,56)
placements=[J for h in range(1,56//w+1) for r in (0,1) for s in range(57-h*w)
            if set(J:=tuple(sorted(s+h*(w-i if r else i) for i in I)))<=set(model)]
print("exact window tests, best, excluded placements in turn-9 witness 4",tests,best,placements)
```
