```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, isqrt, prod
from fractions import Fraction as F
import sympy as sp

# Target unresolved five-hit curves having TWO maps of the same degree
# to the SAME rank-one elliptic curve (Dem'janenko's method). In contrast
# to a single rank-one four-hit curve, two such maps give a height bound.
P=(0,8,11,12,22,25,32,41,45,48,50,51,55)
def canon(I):
    a=I[0]; g=gcd(*(i-a for i in I))
    J=tuple((i-a)//g for i in I)
    return min(J,tuple(J[-1]-i for i in J[::-1]))
@lru_cache(None)
def fac(n):
    return tuple((int(p),int(e)) for p,e in sp.factorint(abs(n)).items())
@lru_cache(None)
def model(J):
    i=J[0]; u,v,w=(s-i for s in J[1:])
    r=(-v*w,-u*w,-u*v)
    h,k=r[1]-r[0],r[2]-r[1]
    g=prod(p**(e//2) for p,e in fac(gcd(h,k)))
    # E: y²=x(x+h/g²)(x-k/g²).
    # If the global slope is l, x=(uvw*l/(1+i*l)-r[1])/g².
    return (h//g**2,k//g**2),(i,u*v*w,r[1],g)
def twins(I):
    D=defaultdict(list)
    for J in combinations(I,4):
        E,M=model(J); D[E].append((J,M))
    return [(E,T) for E,T in D.items() if len(T)>=2]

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
        return v | (2 if t in (3,7) else 0) | (4 if t in (3,5) else 0)
    return v | (int(pow(n%p,(p-1)//2,p)!=1)<<1)
def local(r,p):
    m=3 if p==2 else 2
    b=[]
    for i in range(3):
        h=[r[i]-x for x in r]
        h[i]=prod(k for k in h if k)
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
def rank_upper(E):
    h,k=E; r=(-h,0,k); ps=[p for p,e in fac(2*h*k*(h+k))]
    S=(-1,*ps); rows=[1]
    for p in ps:
        b=local(r,p)
        if b is None: continue
        m=3 if p==2 else 2
        cols=[loc(z,p) for z in S]
        cols += [z<<m for z in cols]
        for j in range(1,1<<(2*m)):
            if all(not ((z&j).bit_count()%2) for z in b):
                insert(rows,sum((((z&j).bit_count()%2)<<n) for n,z in enumerate(cols)))
    return 2*len(S)-len(rows)-2

short4={(0,1,4,9),(0,1,9,16)}
for u,vs in {1:(2,3,4,5,6,8,9,13,15,16),2:(3,7,11,13,15),3:(4,5,7,8,11),
             4:(5,7,9),5:(6,8,11,12,13),6:(11,),7:(8,9),8:(9,)}.items():
    short4.update((0,u,v,u+v) for v in vs)
known={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
       (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18)}
short={canon((0,*c)) for c in combinations(range(1,19),4)}
short={I for I in short-known if not any(canon(J) in short4 for J in combinations(I,4))}
model5={canon(J) for J in combinations(P,5)}
todo={I:twins(I) for I in short|model5 if twins(I)}
print("unresolved five-shapes with repeated elliptic quotient: short, in SAT model",
      len(short&todo.keys()),len(model5&todo.keys()),flush=True)
stats=Counter()
targets=[]
for I,T in todo.items():
    for E,maps in T:
        u=rank_upper(E)
        stats[("short" if I in short else "long",u)]+=1
        if u==1: targets.append((I,E,maps))
print("repeated-quotient rank upper bounds",sorted(stats.items()),flush=True)

# Exact duplication height bounds, using the middle root as origin of
# the x-coordinate. F=(a²+hk*b²)² >= max(|a|,|b|)^4 at the real place.
# Bound gcd(F,G) on every primitive projective p-adic chart; if p|b then
# F is already a unit. Thus h(P)-log(D)/3 <= lim 4^-n h(2^nP)
# <= h(P)+log(U)/3, h=log(max(|a|,|b|)).
@lru_cache(None)
def height_constants(E):
    h,k=E; A=h-k; B=-h*k
    U=max((1-B)**2,4*(1+abs(A)-B))
    D=1; exps=[]
    for p,e in fac(2*h*k*(h+k)):
        roots=[0]; M=1; depth=0
        while roots:
            MM=M*p
            roots=[x for r in roots for j in range(p) if
                   ((x:=r+M*j)**2-B)**2%MM==0 and 4*x*(x*x+A*x+B)%MM==0]
            if roots: depth+=1
            M=MM
        D*=p**depth; exps.append((p,depth))
    return D,U,tuple(exps)
def twice(E,x):
    if x is None: return None
    h,k=E; a,b=x.numerator,x.denominator
    den=4*a*b*(a+h*b)*(a-k*b)
    return F((a*a+h*k*b*b)**2,den) if den else None
def H(x):
    return 1 if x is None else max(abs(x.numerator),x.denominator)
def ceil_log2(n): return (n-1).bit_length()
def ceildiv(a,b): return -((-a)//b)
def bound_for_divisors(E,m):
    i,d,r,g=m
    x=F(-r,g*g)
    D,U,_=height_constants(E)
    for _ in range(3): x=twice(E,x)
    # Any free generator must either already equal the constant point
    # modulo torsion up to sign, or have canonical height at most 1/4
    # as large. This bounds its naive numerator AND denominator.
    e=ceildiv(4**4*ceil_log2(D)+3*ceil_log2(H(x))+ceil_log2(U),3*4**4)
    return 1<<e

# A height survey and an exact list of all possible missing generators
# for one of the model's five-index targets (prefer a tractable bound).
targets.sort(key=lambda t:(t[0] not in model5,max(t[1]),t[0][-1],t[0]))
print("rank-at-most-one repeated quotients in prior model",
      [(I,E) for I,E,_ in targets if I in model5],flush=True)
print("short rank-at-most-one shapes",len({I for I,E,T in targets if I in short}))
if targets:
    sample=targets[:min(10,len(targets))]
    for I,E,T in sample:
        D,U,vals=height_constants(E)
        print("height certificate",I,E,"D,U",D,U,"valuation caps",vals,
              "generator search H <=",min(bound_for_divisors(E,m) for J,m in T),flush=True)
    I,E,T=min(sample,key=lambda t:min(bound_for_divisors(t[1],m) for J,m in t[2]))
    cap=min(bound_for_divisors(E,m) for J,m in T)
    h,k=E
    ds=[1]
    for p,_ in fac(h*k): ds += [p*a for a in ds]
    pts=set()
    if cap<=200000:
        for d in ds:
            for n in range(1,isqrt(cap//d)+1):
                for a in (d*n*n,-d*n*n):
                    for v in range(1,isqrt(cap)+1):
                        if gcd(a,v)!=1: continue
                        b=v*v
                        y=a*(a+h*b)*(a-k*b)
                        if y>=0 and isqrt(y)**2==y: pts.add(F(a,b))
        print("selected seed, placements, common curve, maps",I,
              [J for J in combinations(P,5) if canon(J)==I],E,T)
        print("all nonzero rational abscissae of height <=",cap,
              "on selected curve",list(map(str,sorted(pts))))
    else:
        print("selected generator search cap too large for this pass",cap)
```
