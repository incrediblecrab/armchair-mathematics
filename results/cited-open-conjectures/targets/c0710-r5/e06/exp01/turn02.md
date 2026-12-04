```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
import sympy as sp

S = (0,5,14,16,17,18,24,27,28,35,43,47,50)
x = sp.symbols("x")

@lru_cache(None)
def scale(A,B):
    g = gcd(A,B)
    return next(u for u in range(isqrt(g),0,-1) if g%(u*u)==0)

def double(A,B,P):
    if P is None or not P[1]:
        return None
    h,v = P
    m = (3*h*h+2*(A+B)*h+A*B)/(2*v)
    z = m*m-A-B-2*h
    return z, m*(h-z)-v

def infinite(A,B,h,v):
    P = (F(h),F(v))
    assert P[1]**2 == P[0]*(P[0]+A)*(P[0]+B)
    U = double(A,B,P)
    V = double(A,B,U)
    # Full rational 2-torsion: torsion order divides 6 or 8 (Mazur).
    return V is not None and V[1]!=0 and V!=(U[0],-U[1])

@lru_cache(None)
def witness(A,B):
    for d,lim in ((1,3500),(2,1200),(3,1200),(4,800)):
        for lo,hi in ((1,lim),(max(-lim,-B*d*d+1),-A*d*d-1)):
            for h in range(lo,hi+1):
                if gcd(h,d)!=1:
                    continue
                z = h*(h+A*d*d)*(h+B*d*d)
                v = isqrt(z)
                if v*v==z and infinite(A,B,F(h,d*d),F(v,d**3)):
                    return h,d,v
    raise AssertionError((A,B))

exceptional = {}
count = Counter()
for s,b,c,e in combinations(S,4):
    i,j,k = b-s,c-s,e-s
    A,B = i*(k-j),j*(k-i)
    if infinite(A,B,i*j,i*j*k):
        count["infinity point"] += 1
    else:
        u = scale(A,B)
        C,D = A//(u*u),B//(u*u)
        exceptional[C,D] = witness(C,D)
        count["additional point"] += 1
assert sum(count.values())==715
print("independent group-law verification:", dict(count), flush=True)
print("exception certificates (scaled A,B,h,d,v):",
      [(*ab,*pt) for ab,pt in sorted(exceptional.items())], flush=True)

def roots(f):
    return [F(int(r.p),int(r.q)) for r in sp.Poly(f,x).ground_roots()]

@lru_cache(None)
def torsion_x(A,B):
    c = A*B
    E2 = (F(0),F(-A),F(-B))
    candidates = set(E2)
    # A finite double has x >= 0. For order 4 its double must be (0,0).
    t = isqrt(c)
    if t*t==c:
        candidates.update((F(t),F(-t)))
        # Order 8: x(2P)=+sqrt(AB).
        candidates.update(roots((x*x-c)**2-4*t*x*(x+A)*(x+B)))
    # Order 3, then all translates by rational 2-torsion for order 6.
    for h in roots(3*x**4+4*(A+B)*x**3+6*c*x*x-c*c):
        candidates.add(h)
        for r in E2:
            candidates.add(r+(3*r*r+2*(A+B)*r+c)/(h-r))
    result = []
    for h in sorted(candidates):
        z = h*(h+A)*(h+B)
        if z<0:
            continue
        v,w = isqrt(z.numerator),isqrt(z.denominator)
        if v*v==z.numerator and w*w==z.denominator:
            assert not infinite(A,B,h,F(v,w))
            result.append(h)
    return result

shapes = totalT = large = tested = best = 0
denhist = Counter()
maxden, arg = 0,None
for i,j,k in combinations(range(1,57),3):
    A,B = i*(k-j),j*(k-i)
    # x(2P)=(i+j-k)^2/4 for P=(ij,ijk).
    n,c = (i+j-k)**2,A*B
    if n and n*n!=16*c and 3*n**4+16*(A+B)*n**3+96*c*n*n-256*c*c:
        continue
    assert not infinite(A,B,i*j,i*j*k)
    shapes += 1
    u = scale(A,B)
    tx = torsion_x(A//(u*u),B//(u*u))
    # O maps to T=0; X=ij maps to quartic infinity.
    Ts = {F(0)} | {F(i*j*k)/(u*u*h-i*j) for h in tx if u*u*h!=i*j}
    totalT += len(Ts)
    denhist[len(Ts)] += 1
    for T in Ts:
        q = T.denominator
        if q>maxden:
            maxden,arg = q,(i,j,k,str(T))
        if q<=1_000_000:
            continue
        large += 1
        for s in range(57-k):
            a = T.numerator-s*q
            hits = [n for n in range(57) if a+n*q>=0 and isqrt(a+n*q)**2==a+n*q]
            tested += 1
            best = max(best,len(hits))
            if len(hits)>=13:
                print("WIN",a,q,hits, flush=True)
print("all possible rank-zero shapes (includes some positive rank):",shapes,
      "distinct normalized models:",torsion_x.cache_info().currsize)
print("finite torsion T per shape:",dict(sorted(denhist.items())),
      "shape-T incidences:",totalT,"maximum denominator:",maxden,arg)
print("T above cutoff:",large,"placements requiring square counts:",tested,
      "best among those placements:",best if tested else None)
```
