```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod

# Finish the one remaining triple-bearing mask in BOTH orientations.
# X=35*(x+46)/(x+4), W=20*(x+46)/(x+19)=56*X/(X+63).
# On E:y²=X(X+7)(X-5), the two right sides are respectively
# 210²*prod(x+j for j in (4,39,46,53))/(x+4)^4 and
#  90²*prod(x+j for j in (19,39,46,55))/(x+19)^4.
S = (0,1,4,12,19,29,33,38,39,46,52,53,55)
J = (4,19,39,46,53,55)
R = (-7,0,5)
def rhs(x):
    return x*(x+7)*(x-5)
def sq(n):
    return n >= 0 and isqrt(n)**2 == n
def squareq(v):
    v=F(v)
    return sq(v.numerator) and sq(v.denominator)

# Independently verify the rank-one upper bound used below.
def image(c,b):
    D=c*c-4*b
    ds=[e for e in range(1,abs(b)+1) if b%e==0 and
        all(e%(j*j) for j in range(2,isqrt(e)+1))]
    places=[]
    for p,M in ((2,256),(3,27),(5,125),(7,343)):
        if (2*b*D)%p:
            continue
        Q={i*i%M for i in range(M)}
        V={i*i%M for i in range(0,M,p)}
        places.append((M,Q,V))
    out=[]
    for d in ds:
        for e in (d,-d):
            f=b//e
            if e<0 and f<0 and (c<=0 or D<0):
                continue
            if all(any((e*v*v+c*v+f)%M in Q for v in Q) or
                   any((e+c*v+f*v*v)%M in Q for v in V)
                   for M,Q,V in places):
                out.append(e)
    return tuple(sorted(out))
I,II=image(-19,84),image(38,25)
assert len(I)*len(II)<16
print("2-isogeny image bounds on the translate at -7:",I,II)
red=[(p,1+sum((y*y-rhs(x))%p==0 for x in range(p) for y in range(p)))
     for p in (11,13)]
assert gcd(*(v for p,v in red))==4
print("good reductions:",red,"torsion exactly the four rational 2-torsion points")

def add(P,Q):
    if P is None or Q is None:
        return Q if P is None else P
    x,y=P
    u,v=Q
    if x==u and y==-v:
        return None
    s=(3*x*x+4*x-35)/(2*y) if x==u else (v-y)/(u-x)
    w=s*s-2-x-u
    return w,s*(x-w)-y
def dbl(P,k):
    for _ in range(k):
        P=add(P,P)
    return P
def height(P):
    return 1 if P is None else max(abs(P[0].numerator),P[0].denominator)
tors=[None]+[(F(r),F(0)) for r in R]
G=(F(-1),F(6))

# h=log2 H; lambda(P)=lim h(2^k P)/4^k is twice the canonical
# height (base 2). Prove uniform bounds h-6 <= lambda <= h+4.
def dup(u,v):
    return (u*u+35*v*v)**2,4*u*v*(u+7*v)*(u-5*v)
def gcd_exp(p):
    # Primitive charts (u:1) and (1:v), p|v in the latter.
    prev=[(False,0),(True,0)]
    m=1
    counts=[]
    while prev:
        M=m*p
        fresh=[]
        for inv,z in prev:
            for t in range(z,M,m):
                if inv and t%p:
                    continue
                a,b=dup(1,t) if inv else dup(t,1)
                if a%M==0 and b%M==0:
                    fresh.append((inv,t))
        counts.append(len(fresh))
        prev,m=fresh,M
        assert len(counts)<12
    return len(counts)-1,counts
ginfo={p:gcd_exp(p) for p in (2,3,5,7)}
C=prod(p**e for p,(e,_) in ginfo.items())
print("duplication gcd prime exponents and projective lift counts:",ginfo,
      "uniform gcd divisor",C)
# No other prime divides both coordinates: at a common root mod an
# odd prime the second forces u/v=0,-7,5 or infinity, and the first
# then forces the prime to divide 35,84,60 or 1, respectively.
# The raw numerator is >= H^4 and both coordinates are <= 1296 H^4.
assert C<=2**18 and 1296<=2**12
H4=height(dbl(G,2))
assert 2**9 < H4 < 2**10
print("H(4G) =",H4,"so (9-6)/16 < lambda(G) < (10+4)/16")

# If G=m*G0+torsion with |m|>=2, lambda(G0)<1/4 and
# H(G0)<2^(6+1/4)<128. On an integral monic Weierstrass model,
# denominators of rational abscissae are squares. Exhaust that box.
small=[]
for v in range(1,isqrt(128)+1):
    for u in range(-128,129):
        if gcd(u,v)!=1:
            continue
        x=F(u,v*v)
        if not squareq(rhs(x)) or rhs(x)==0:
            continue
        y2=rhs(x)
        y=F(isqrt(y2.numerator),isqrt(y2.denominator))
        small.append((x,height(dbl((x,y),3))))
print("small nontorsion abscissae:",len(small),
      "minimum H(8P):",min(h for x,h in small))
# lambda(P) >= (log2 H(8P)-6)/64, so none can be G0.
assert all(h > 2**22 for x,h in small)
print("G=(-1,6) generates the rank-one free quotient")

# For finite X,W, the matrix (56,0;1,63) and its projective inverse
# (63,0;-1,56) have maximum row sum <=64. Thus |h(X)-h(W)|<=6,
# and |lambda(P)-lambda(Q)|<=16. Write P=nG+T1, Q=mG+T2.
# If |n|!=|m|, (2*max(|n|,|m|)-1)*lambda(G)<=16. Since
# lambda(G)>1/8, both coefficients are <=64. Equal magnitudes
# instead imply W=x(P+T) for one of the four torsion translations.
def rational_roots(a,b,c):
    if not a:
        assert b or c
        return {F(-c,b)} if b else set()
    d=b*b-4*a*c
    return {F(-b+s*isqrt(d),2*a) for s in (-1,1)} if sq(d) else set()
equal_X=set()
for r in [None,*R]:
    if r is None:
        A,B,C0,D=1,0,0,1
    else:
        k=prod(r-t for t in R if t!=r)
        A,B,C0,D=r,k-r*r,1,-r
    roots=rational_roots(56*C0-A,56*D-B-63*A,-63*B)
    ok={X for X in roots if X!=-63 and C0*X+D and squareq(rhs(X))}
    equal_X.update(ok)
    print("equal-height torsion translate",r,"rational roots",sorted(map(str,roots)),
          "on E away from poles",sorted(map(str,ok)))

PX=set(equal_X)
P=None
checked=set()
for n in range(65):
    for T in tors:
        V=add(P,T)
        if V is None:
            continue
        X=V[0]
        if X in checked or X==-63:
            continue
        checked.add(X)
        W=56*X/(X+63)
        if squareq(rhs(W)):
            PX.add(X)
    P=add(P,G)
print("distinct bounded-multiple abscissae checked",len(checked),
      "complete finite X passing both product tests:",sorted(map(str,PX)))
xs={F(-4),F(-19)} | {1470/(X-35)-4 for X in PX if X!=35}
print("all finite original x to check, including the two chart poles:",
      sorted(map(str,xs)),"X=35 denotes the constant progression")
jlist=set()
wins=[]
def fit_offsets(x,J):
    # Use any nonzero term as square-class anchor, allowing either
    # sign of the original step and zero at an endpoint.
    w=next(x+j for j in J if x+j)
    return all(squareq(w*(x+j)) for j in J)
for x in sorted(xs):
    if fit_offsets(x,J):
        jlist.add(x)
    if not fit_offsets(x,S):
        continue
    p,d=x.as_integer_ratio()
    a,q=(p*p,p*d) if p else (0,55)
    hits=[(i,isqrt(a+q*i)) for i in range(56) if sq(a+q*i)]
    if len(hits)>=13:
        wins.append((a,q,hits))
print("complete nonconstant intercept/step list on the six original indices",J,
      ":",sorted(map(str,jlist)))
print("complete list on the remaining shifted-product mask",S,":",
      sorted(str(x) for x in xs if fit_offsets(x,S)),"wins:",wins)
```
