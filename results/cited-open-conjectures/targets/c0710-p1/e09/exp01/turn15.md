```python
from fractions import Fraction as F
from itertools import product
from math import gcd, isqrt, prod
from sympy import primerange

# Resolve the rank-zero real quadratic cover, retaining both orientations.
# Elements are a+b*sqrt(17); the three cubic roots and X multiplier
# are those of turn 14, converted from the integral basis.
def K(a=0,b=0): return (F(a),F(b))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def neg(x): return (-x[0],-x[1])
def mul(x,y): return (x[0]*y[0]+17*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
def div(x,y):
    n=y[0]*y[0]-17*y[1]*y[1]
    a,b=mul(x,(y[0],-y[1]))
    return (a/n,b/n)
def fsqrt(z):
    if z<0: return None
    a,b=isqrt(z.numerator),isqrt(z.denominator)
    return F(a,b) if a*a==z.numerator and b*b==z.denominator else None
def ksqrt(x):
    h=fsqrt(x[0]**2-17*x[1]**2)
    if h is None: return None
    for t in (h,-h):
        a=fsqrt((x[0]+t)/2)
        if a:
            y=(a,x[1]/(2*a))
            if mul(y,y)==x: return y
    b=fsqrt(x[0]/17) if not x[1] else None
    return (F(0),b) if b is not None else None
roots=(K(),K(F(13,2),F(3,2)),K(F(-149,2),F(3,2)))
m=K(-14,-6)
A=neg(add(roots[1],roots[2]))
B=mul(roots[1],roots[2])
def f(x):
    return mul(x,mul(sub(x,roots[1]),sub(x,roots[2])))
def plus(P,Q):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if y==neg(w): return None
        h=div(add(mul(x,add(mul(K(3),x),mul(K(2),A))),B),mul(K(2),y))
    else:
        h=div(sub(w,y),sub(z,x))
    xx=sub(sub(sub(mul(h,h),A),x),z)
    return xx,sub(mul(h,sub(x,xx)),y)

x0=div(m,K(2))
y0=ksqrt(f(x0))
assert y0 is not None
gens=[(r,K()) for r in roots[:2]]+[(x0,y0)]
points={None}
front=[None]
while front:
    P=front.pop()
    for Q in gens:
        R=plus(P,Q)
        if R not in points:
            assert R is None or mul(R[1],R[1])==f(R[0])
            points.add(R); front.append(R)
    assert len(points)<=128
print("rank-zero model roots, multiplier, base point:",roots,m,(x0,y0))
print("group size from 2-torsion and s=1:",len(points))
def mod(z,p):
    return z.numerator*pow(z.denominator,-1,p)%p
bound=0
for p in map(int,primerange(5,500)):
    if p==17: continue
    for d in range(p):
        if (d*d-17)%p: continue
        es=[(mod(a,p)+mod(b,p)*d)%p for a,b in roots]
        if len(set(es))!=3: continue
        ct=1
        for x in range(p):
            z=prod(x-e for e in es)%p
            ct+=1 if not z else (2 if pow(z,(p-1)//2,p)==1 else 0)
        if gcd(bound,ct)!=bound:
            bound=gcd(bound,ct)
            print("  good split reduction (p,D,#E,gcd)",(p,d,ct,bound))
        if bound==len(points): break
    if bound==len(points): break
assert bound==len(points)
rat=[]
for x in sorted({P[0] for P in points if P is not None}):
    r=div(x,m)
    den=add(K(1),mul(K(7),r))
    s=div(sub(K(5),r),den) if den!=K() else None
    if s is not None and not s[1]: rat.append(s[0])
    print("  torsion X",x,"inverse root ratio",s)
print("O corresponds to L3=0, s=-1/7; finite rational inverse ratios:",rat)
slist=[F(-1,7)]+rat
def fits(s):
    return all(fsqrt(((51-d)+(d-3)*s*s)/48) is not None
               for d in (0,1,3,51,52,54))
print("ratios in domain s>0 passing all six exact square tests:",
      sorted({s for s in slist if s>0 and fits(s)}))

# Can the necessary split-prime residue restrictions be certified
# using just the six squares, without the large MW sieve?
for I,b,c,p in [((0,1,3,51,52,54),3,51,13),
                 ((0,1,2,51,53,54),0,51,11)]:
    sq={z*z%p for z in range(p)}
    ratios=[(u,v) for u,v in [(s,1) for s in range(p)]+[(1,0)]
            if all((c-b)*((c-d)*v*v+(d-b)*u*u)%p in sq for d in I)]
    print("direct local root ratios:",I,"mod",p,ratios)
```
