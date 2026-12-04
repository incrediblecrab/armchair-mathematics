```python
from fractions import Fraction as F
from itertools import product
from functools import reduce
from math import gcd,isqrt,prod
import sympy as s

# The leading union has two tied pairs. Use the one with smaller cubic roots.
A=(0,1,12,24); B=(0,12,23,24); I=tuple(sorted(set(A+B)))
t=s.symbols('t')
f=lambda J:s.prod(t-i for i in J)
assert s.expand(f(A).subs(t,24-t)-f(B))==0
z0=-33*t/(t-12)
assert s.cancel(z0*(z0+66)*(z0-3)-198**2*f(A)/(t-12)**4)==0
assert s.cancel(z0.subs(t,24-t)+66+z0)==0
print("Leading union, pair, lift:",I,A,B,"(t,y)->(24-t,y)")
print("E: Y²=z(z+66)(z-3); z=-33t/(t-12), Y=198y/(t-12)^2, z'=-66-z")
es=(-66,0,3)
def add(P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w:return None
        m=F(3*x*x+126*x-198,2*y)
    else:m=F(w-y,z-x)
    h=m*m-63-x-z
    return h,m*(x-h)-y
def coord(P):return P[0] if P is not None else None
def H(z):return max(abs(z.numerator),z.denominator) if z is not None else 1
def sqrtF(w):
    if w<0:return None
    a,b=w.numerator,w.denominator
    return F(isqrt(a),isqrt(b)) if isqrt(a)**2==a and isqrt(b)**2==b else None
def on(z):return z is None or sqrtF(z*(z+66)*(z-3)) is not None
Ts=[None]+[(F(e),F(0)) for e in es]
G=F(-33),F(198)
orders={p:1+sum((y*y-x*(x+66)*(x-3))%p==0 for x,y in product(range(p),repeat=2))
        for p in (5,7,13,17,19,29,31)}
print("Good reduction group orders:",orders,"gcd",reduce(gcd,orders.values()),"2G",add(G,G))
assert reduce(gcd,orders.values())==4 and add(G,G) is not None

# Standard rational 2-isogeny descent at a chosen root, finite local certificates.
def local(d,a,b,p,k):
    M=p**k
    sq={x*x%M for x in range(M//2+1)}
    return (any((d*x**4+a*x*x+b//d)%M in sq for x in range(M//2+1))
        or any(((b//d)*x**4+a*x*x+d)%M in sq for x in range(0,M//2+1,p)))
def descent(a,b):
    D=[1]
    for p in s.factorint(abs(b)):D += [p*x for x in D]
    D += [-x for x in D]
    cert={};keep=[]
    for d in sorted(D):
        if d<0 and b//d<0 and (a<=0 or a*a<4*b):cert[d]="real";continue
        for p in s.factorint(abs(2*b*(a*a-4*b))):
            M=next((p**k for k in range(1,12 if p==2 else 4) if not local(d,a,b,p,k)),None)
            if M is not None:cert[d]=M;break
        else:keep.append(d)
    return keep,cert
for e in es:
    a=3*e+63;b=prod(e-j for j in es if j!=e)
    S,C=descent(a,b);D,K=descent(-2*a,a*a-4*b)
    if len(S)*len(D)==8:
        print("Rank 1: shifted root, (a,b), surviving image bounds, eliminated squareclass:modulus",
              e,(a,b),S,D,C,K)
        break
else:raise AssertionError("rank upper bound")

# Exact projective duplication bound. F0 >= H^4, |F0|,|F1| <= 199² H^4.
def dup(X,Z):return (X*X+198*Z*Z)**2,4*X*Z*(X+66*Z)*(X-3*Z)
# Away from 2,3,11,23 a common prime is impossible by checking X=0,-66Z,3Z or Z=0.
bad={}
for p in (2,3,11,23):
    for k in range(1,10):
        M=p**k
        mx=max(max(gcd(gcd(*dup(x,1)),M) for x in range(M)),
               max(gcd(gcd(*dup(1,z)),M) for z in range(0,M,p)))
        if mx<M:
            bad[p]=(M,mx);break
    else:raise AssertionError(p)
lo=prod(x[1] for x in bad.values());hi=199**2
print("Primitive duplication gcd, p:(test modulus,max gcd):",bad,"global gcd divisor",lo,
      "upper coefficient",hi)
R=G;k=4
for _ in range(k):R=add(R,R)
Hk=H(coord(R)); K=4**k
print("H(z(16G)) =",Hk)
# For C(P)=2*hhat(P), -log(lo)/3 <= C(P)-log H(z(P)) <= log(hi)/3.
# If G=mG0+T with |m|>=2, C(G0)<=C(G)/4. Enumerate every possible G0.
hmax=0
while (hmax+1)**(12*K)<=lo**(4*K)*Hk**3*hi:hmax+=1
small={None}
for b in range(1,isqrt(hmax)+1):
    for a in range(-hmax,hmax+1):
        if gcd(a,b)!=1:continue
        n=a*(a+66*b*b)*(a-3*b*b)
        if n>=0 and isqrt(n)**2==n:small.add(F(a,b*b))
def multiples(G,nmax):
    R=None; pts={}
    for n in range(nmax+1):
        for j,T in enumerate(Ts):pts[coord(add(R,T))]=n,j
        R=add(R,G)
    return pts
pts=multiples(G,16)
outside=small-pts.keys()
print("Generator certificate: hmax, #small, outside <G,T>:",hmax,len(small),sorted(map(str,outside)))
if outside:
    print("Small point coordinates for saturation:",sorted(map(str,small)))
    raise SystemExit
print("All small coordinates (z,|m|,torsion label O,-66,0,3):",
      sorted((str(z),*pts[z]) for z in small))

# The height ratio of z -> -66-z and its inverse is <=67.
D=0
while Hk**(3*(D+1))<=lo**(D+1)*(67**3*lo*hi)**K:D+=1
bound=(D+1)//2
print("Certified |m²-n²| bound and unequal-case max(|m|,|n|):",D,bound)
pts=multiples(G,bound)
L=lambda z:-66-z if z is not None else None
unequal={z for z,(m,j) in pts.items() if L(z) in pts and m!=pts[L(z)][0]}
print("Unequal: tested",len(pts),"projective z; solutions (z,m,T,z',n,T'):",
      sorted((str(z),*pts[z],str(L(z)),*pts[L(z)]) for z in unequal))

Z=s.symbols("Z")
equal=set()
for e in [None,*es]:
    if e is None:a,b,c,d=1,0,0,1
    else:a,b,c,d=e,prod(e-i for i in es if i!=e)-e*e,1,-e
    poly=s.Poly((a*Z+b)-(-66-Z)*(c*Z+d),Z)
    assert not poly.is_zero
    roots={F(int(x.p),int(x.q)) for x in poly.ground_roots()}
    if poly.degree()<2:roots.add(None)
    ok={z for z in roots if on(z) and on(L(z))}
    print("Equal U, polynomial, projective roots, on E:",e,poly.as_expr(),
          sorted(map(str,roots)),sorted(map(str,ok)))
    equal.update(ok)
def slope(z):
    if z is None:return F(12)
    return None if z==-33 else 12-F(396,z+33)
slopes={slope(z) for z in unequal|equal}
print("ALL projective candidate slopes:",sorted(map(str,slopes)))
def square(n):return n>=0 and isqrt(n)**2==n
for t0 in sorted(x for x in slopes if x is not None):
    for sign in (1,-1):
        w=[sign*(i*t0.denominator-t0.numerator) for i in I]
        if min(w)<0:
            print("Rejected t,sign,negative index:",t0,sign,I[w.index(min(w))]);continue
        h=max(w)
        bad=[(i,h*y) for i,y in zip(I,w) if not square(h*y)]
        if bad:
            print("Rejected t,sign,nonsquare product:",t0,sign,bad[0]);continue
        print("Realized leading union at t,sign:",t0,sign)
        windows=[]
        for d in (1,2):
            for j in range(57-d*I[-1]):
                r=j+d*t0
                vals=[sign*(i*r.denominator-r.numerator) for i in range(57)]
                scale=max(vals[j+d*i] for i in I)
                hits=[i for i in range(57) if square(scale*vals[i])]
                assert all(j+d*i in hits for i in I)
                windows.append((len(hits),-sign*scale*r.numerator,sign*scale*r.denominator,hits))
        print("Max over both dilations and all placements: (#hits,a,q,hits)",max(windows))
print("N=57 benchmark indices:",[i for i in range(57) if square(1+24*i)])
```
