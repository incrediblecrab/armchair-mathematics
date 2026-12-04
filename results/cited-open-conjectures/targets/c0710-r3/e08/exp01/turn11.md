```python
from fractions import Fraction as F
from itertools import product
from functools import reduce
from math import gcd, isqrt, prod
import sympy as s

# Positive control chosen BEFORE solving: the odd roots 1,3,5,7 and their
# triples give two distinct four-sets in 1+8i. The previous sweep's assertion
# required a positive control from two classes in which it actually found none.
A=(0,1,3,6)
B=(1,10,28,55)
I=tuple(sorted(set(A+B)))
assert B==tuple(1+9*i for i in A)
t=s.symbols("t")
f=lambda J:s.prod(t-i for i in J)
assert s.expand(f(B)-9**4*f(A).subs(t,(t-1)/9))==0

es=(-12,0,3)
z0=6-18/t
assert s.cancel(z0*(z0+12)*(z0-3)-18**2*f(A)/t**4)==0
z=s.cancel(-12+180/(z0+12))              # translate A point by (-12,0)
w=s.cancel(z0.subs(t,(t-1)/9))           # B point on the very same curve
assert s.cancel(z-(-2+10/(t-1)))==0
assert s.cancel(5*w+81*z+132)==0
print("Positive control A,B; square lift (t,y)->((t-1)/9,y/81):",A,B)
print("E: Y²=z(z+12)(z-3); comparison 5w=-81z-132, z=-2+10/(t-1)")

def square(n):return n>=0 and isqrt(n)**2==n
def add(P,Q):
    if P is None:return Q
    if Q is None:return P
    x,y=P;v,h=Q
    if x==v:
        if y==-h:return None
        m=F(3*x*x+18*x-36,2*y)
    else:m=F(h-y,v-x)
    u=m*m-9-x-v
    return u,m*(x-u)-y
def coord(P):return P[0] if P is not None else None
def H(x):return 1 if x is None else max(abs(x.numerator),x.denominator)
def on(x):
    if x is None:return True
    p,q=x.numerator,x.denominator
    return square(q*p*(p+12*q)*(p-3*q))
Ts=[None]+[(F(e),F(0)) for e in es]
G=F(6),F(-18)
orders={p:1+sum((y*y-x*(x+12)*(x-3))%p==0 for x,y in product(range(p),repeat=2))
        for p in (7,11,13,17,19,23,29,31)}
print("Good reduction orders, gcd, 2G:",orders,reduce(gcd,orders.values()),add(G,G))
assert reduce(gcd,orders.values())==4 and add(G,G) is not None

def local(d,a,b,p,k):
    M=p**k
    sq={x*x%M for x in range(M//2+1)}
    return (any((d*x**4+a*x*x+b//d)%M in sq for x in range(M//2+1)) or
            any(((b//d)*x**4+a*x*x+d)%M in sq for x in range(0,M//2+1,p)))
def descent(a,b):
    D=[1]
    for p in s.factorint(abs(b)):D += [int(p)*x for x in D]
    D += [-x for x in D]
    keep=[]; cert={}
    for d in sorted(D):
        if d<0 and b//d<0 and (a<=0 or a*a<4*b):cert[d]="real";continue
        for p in s.factorint(abs(2*b*(a*a-4*b))):
            M=next((p**k for k in range(1,10 if p==2 else 4) if not local(d,a,b,p,k)),None)
            if M is not None:cert[d]=M;break
        else:keep.append(d)
    return keep,cert
for e in es:
    a=9+3*e;b=prod(e-j for j in es if j!=e)
    S,C=descent(a,b);D,K=descent(-2*a,a*a-4*b)
    if len(S)*len(D)==8:
        print("Rank-one descent: root,(a,b),images,eliminations:",e,(a,b),S,D,C,K)
        break
else:raise AssertionError("rank upper bound")

def dup(X,Z):return (X*X+36*Z*Z)**2,4*X*Z*(X+12*Z)*(X-3*Z)
bad={}
for p in (2,3,5):
    for k in range(1,12):
        M=p**k
        mx=max(max(gcd(gcd(*dup(x,1)),M) for x in range(M)),
               max(gcd(gcd(*dup(1,y)),M) for y in range(0,M,p)))
        if mx<M:
            bad[p]=(M,mx);break
    else:raise AssertionError(p)
lo=prod(x[1] for x in bad.values());hi=37**2
R=G
for _ in range(3):R=add(R,R)
hk=H(coord(R)); K=64
print("Duplication certificates p:(modulus,max gcd), lo,hi,H(8G):",bad,lo,hi,hk)
def multiples(n):
    R=None; pts={}
    for i in range(n+1):
        for j,T in enumerate(Ts):pts[coord(add(R,T))]=i,j
        R=add(R,G)
    return pts
h=0
while (h+1)**(12*K)<=lo**(4*K)*hk**3*hi:h+=1
small={None}
for b in range(1,isqrt(h)+1):
    for a in range(-h,h+1):
        if gcd(a,b)==1 and square(a*(a+12*b*b)*(a-3*b*b)):small.add(F(a,b*b))
pts=multiples(12)
print("Generator saturation: max height of putative proper divisor, small z, missing:",
      h,sorted(map(str,small)),sorted(map(str,small-pts.keys())))
assert small<=pts.keys()

# Both projective map heights are bounded by 213. Work without logarithmic rounding.
D=0
while hk**(3*(D+1))<=lo**(D+1)*(213**3*lo*hi)**K:D+=1
pts=multiples((D+1)//2)
L=lambda x:None if x is None else (-81*x-132)/5
unequal={x for x,(m,_) in pts.items() if L(x) in pts and m!=pts[L(x)][0]}
print("Unequal: |m²-n²| bound, max multiplier, #z tested, exact solutions:",
      D,(D+1)//2,len(pts),[(str(x),pts[x],str(L(x)),pts[L(x)]) for x in unequal])
Z=s.symbols("Z")
equal=set()
for e in [None,*es]:
    if e is None:a,b,c,d=1,0,0,1
    else:a,b,c,d=e,prod(e-i for i in es if i!=e)-e*e,1,-e
    poly=s.Poly(5*(a*Z+b)+(81*Z+132)*(c*Z+d),Z)
    assert not poly.is_zero
    roots={F(int(x.p),int(x.q)) for x in poly.ground_roots()}
    if poly.degree()<2:roots.add(None)
    ok={x for x in roots if on(x) and on(L(x))}
    equal.update(ok)
    print("Equal U, polynomial, rational projective roots, on E:",
          e,poly.as_expr(),sorted(map(str,roots)),sorted(map(str,ok)))
def slope(x):
    return F(1) if x is None else None if x==-2 else 1+F(10,x+2)
ts={slope(x) for x in unequal|equal}
print("ALL slopes including poles:",sorted(map(str,ts)))
solutions=[]
for t0 in sorted(x for x in ts if x is not None):
    for sg in (-1,1):
        vals=[sg*(i*t0.denominator-t0.numerator) for i in I]
        if min(vals)<0:continue
        scale=next(y for y in vals if y)
        if all(square(scale*y) for y in vals):
            solutions.append((t0,sg))
print("ALL realizing finite signed slopes:",solutions)
assert (F(-1,8),1) in solutions
for r,sg in solutions:
    for j in range(57-I[-1]):
        t0=j+r
        vals=[sg*((j+i)*t0.denominator-t0.numerator) for i in I]
        scale=next(y for y in vals if y)
        a,q=-sg*scale*t0.numerator,sg*scale*t0.denominator
        hits=[i for i in range(57) if square(a+q*i)]
        assert all(j+i in hits for i in I)
        print("Exact realized embedding (#hits,a,q,indices):",len(hits),a,q,hits)
print("Independent benchmark:",[i for i in range(57) if square(1+24*i)])
```
