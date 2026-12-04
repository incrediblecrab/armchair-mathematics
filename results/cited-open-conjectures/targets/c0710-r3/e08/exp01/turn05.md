```python
from fractions import Fraction as F
from math import gcd,isqrt
from itertools import product
from functools import reduce
from collections import Counter
import sympy as s

A=(0,1,2,4); B=(1,4,7,13); I=sorted(set(A+B))
print("A,B, union:",A,B,I)
t=s.symbols('t')
f=lambda A,t:s.prod(t-i for i in A)
assert s.expand(81*f(A,(t-1)/3)-f(B,t))==0
print("Square lift L=(t-1)/3: f_B(t)=81*f_A(L(t)); y maps to y/9.")

# E in z=x-4: Y^2=z(z+4)(z-2).  O is None.
es=(-4,0,2)
def add(P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w:return None
        m=F(3*x*x+4*x-8,2*y)
    else:m=F(w-y,z-x)
    h=m*m-2-x-z
    return h,m*(x-h)-y
def dbl(P): return add(P,P)
def zcoord(P):return P[0] if P is not None else None
def H(z):return max(abs(z.numerator),z.denominator) if z is not None else 1
def sqrtF(w):
    if w<0:return None
    a,b=w.numerator,w.denominator
    return F(isqrt(a),isqrt(b)) if isqrt(a)**2==a and isqrt(b)**2==b else None
def onE(z):
    if z is None:return True
    return sqrtF(z*(z+4)*(z-2)) is not None
Ts=[None]+[(F(e),F(0)) for e in es]
G=F(4),F(-8)
print("G, 2G (nonintegral, hence nontorsion):",G,dbl(G))
orders={}
for p in (5,7,11,13,17,19):
    orders[p]=1+sum((y*y-x*(x+4)*(x-2))%p==0 for x,y in product(range(p),repeat=2))
print("Good reduction group orders / gcd:",orders,reduce(gcd,orders.values()))
assert reduce(gcd,orders.values())==4
def cov(A,B,d,M):
    sq={x*x%M for x in range(M)}
    return any((d*u**4+A*u*u*v*v+(B//d)*v**4)%M in sq
               for u,v in product(range(M),repeat=2) if gcd(gcd(u,v),M)==1)
print("Descent at original x=0: E image <= {1,2,3,6} by x>=0; dual image mod 16:",
      {d:cov(20,4,d,16) for d in (-2,-1,1,2)})
assert [d for d in (-2,-1,1,2) if cov(20,4,d,16)]==[-2,1]

# Duplication: F0=(X^2+8Z^2)^2, F1=4XZ(X+4Z)(X-2Z).
# F0>=H^4; both <=81 H^4. A common prime must divide 2*3:
# if p does not divide 2XZ, X=-4Z or 2Z makes X^2+8Z^2=24Z^2 or 12Z^2.
def dup(X,Z):return (X*X+8*Z*Z)**2,4*X*Z*(X+4*Z)*(X-2*Z)
for p,k in ((2,7),(3,3)):
    M=p**k
    mx=max(gcd(gcd(*dup(x,z)),M) for x,z in product(range(M),repeat=2) if x%p or z%p)
    print("Maximum primitive duplication gcd modulo",M,":",mx)
    assert mx==({2:64,3:9}[p])
lo,hi=576,81
R=G; k=3
for _ in range(k):R=dbl(R)
Hk=H(zcoord(R)); K=4**k
print("H(z(8G)):",Hk)
print("For C(P)=2*hhat(P): 3*4^3*C(G) is between log(Hk^3/576) and log(81*Hk^3).")
print("G generator test: if G=mG0+T, |m|>=2, then naive height H(z(G0)) bounded by",
      end=" ")
hmax=0
while (hmax+1)**(12*K)<=lo**(4*K)*Hk**3*hi:hmax+=1
print(hmax)
R=None; smallmultiples={}
for n in range(13):
    for j,T in enumerate(Ts):
        P=add(R,T)
        smallmultiples[zcoord(P)]=(n,j)
    R=add(R,G)
small={None}
for b in range(1,hmax+1):
    for a in range(-hmax,hmax+1):
        if gcd(a,b)==1 and onE(F(a,b)):small.add(F(a,b))
print("All z of that height (z, |n|, torsion index); torsion indices O,-4,0,2:",
      sorted(((str(z),*smallmultiples[z]) for z in small)))
assert small <= smallmultiples.keys()

# Replace the A point by Q=P+(-4,0). Its coordinate is z=(4-t)/(t-1).
# The B point on E has z'=4-24/(t-1)=-8z-4. These identities are projective.
assert s.cancel(4-24/(t-1)+8*(4-t)/(t-1)+4)==0
# The height ratio of this affine map and its inverse is bounded by 12.
# Thus 3*|m^2-n^2|*C(G) <= log(12^3*576*81).
D=0
while Hk**(3*(D+1)) <= lo**(D+1)*(12**3*lo*hi)**K:D+=1
bound=(D+1)//2
print("Certified |m^2-n^2| upper bound and unequal-case max(|m|,|n|):",D,bound)
R=None; pts={}
for n in range(bound+1):
    for j,T in enumerate(Ts):
        pts[zcoord(add(R,T))]=n,j
    R=add(R,G)
def Lz(z):return -8*z-4 if z is not None else None
unequal=set()
for z,(m,j) in pts.items():
    w=Lz(z)
    if w in pts and m!=pts[w][0]:
        unequal.add(z)
        print("Unequal solution (z,m,T,z',n,T'):",z,m,j,w,*pts[w])
print("Unequal cases: z tested and successes:",len(pts),len(unequal))

# Equal squares: z(+-Q+U) depends only on z(Q), as every U is 2-torsion.
Z=s.symbols("Z")
equal=set()
for e in [None,*es]:
    if e is None:a,b,c,d=1,0,0,1
    else:
        v=reduce(lambda x,y:x*y,(e-i for i in es if i!=e),1)
        a,b,c,d=e,v-e*e,1,-e
    poly=s.Poly((a*Z+b)-(-8*Z-4)*(c*Z+d),Z)
    assert not poly.is_zero
    roots={F(int(x.p),int(x.q)) for x in poly.ground_roots()}
    if poly.degree()<2:roots.add(None)
    ok={z for z in roots if onE(z) and onE(Lz(z))}
    print("Equal U, fixed polynomial, projective rational roots, on E:",
          e,poly.as_expr(),sorted(map(str,roots)),sorted(map(str,ok)))
    equal.update(ok)
def slope(z):
    if z is None:return F(1)
    if z==-1:return None
    return (z+4)/(z+1)
slopes={slope(z) for z in unequal|equal}
print("ALL projective candidate slopes:",sorted(map(str,slopes)))
for t0 in sorted(x for x in slopes if x is not None):
    vals=[i*t0.denominator-t0.numerator for i in I]
    for sign in [1,-1]:
        v=[sign*y for y in vals]
        fail=next((i for i,y in zip(I,v) if y<0),None)
        if fail is not None:
            print("t,sign,negative index:",t0,sign,fail);continue
        h=max(v);bad=[(i,h*y) for i,y in zip(I,v) if isqrt(h*y)**2!=h*y]
        if bad:
            print("t,sign,nonsquare product witness:",t0,sign,bad[0]);continue
        a=-sign*t0.numerator*h;q=sign*t0.denominator*h
        hits=[i for i in range(57) if a+i*q>=0 and isqrt(a+i*q)**2==a+i*q]
        print("REALIZED seed; t,sign,a,q,all 57-index hits:",t0,sign,a,q,hits)
bench=[i for i in range(57) if isqrt(1+24*i)**2==1+24*i]
print("Benchmark:",len(bench),bench)
```
