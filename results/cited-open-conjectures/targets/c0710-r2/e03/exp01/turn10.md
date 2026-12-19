```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as F
from collections import Counter
from math import gcd, lcm, isqrt
from sympy import factorint, primerange

def canon(t):
    g = gcd(*(j-t[0] for j in t))
    u = tuple((j-t[0])//g for j in t)
    return min(u, tuple(u[-1]-j for j in reversed(u)))

def square(x):
    return x >= 0 and isqrt(x.numerator)**2 == x.numerator and isqrt(x.denominator)**2 == x.denominator

def divisors_sf(n):
    v = [1]
    for p in factorint(n):
        v += [p*k for k in v]
    return v

@lru_cache(None)
def residues(d,m):
    return frozenset(d*x*x%m for x in range(m))

@lru_cache(None)
def nonunit_squares(p,m):
    return tuple({x*x%m for x in range(0,m,p)})

# A primitive projective solution of d_i*v_i^2 = r + h_i*v_0^2
# has a unit coordinate modulo p. Normalize it to 1 in each chart.
def local(ds,B,C,p,m):
    ds = tuple(d%m for d in ds)
    R = tuple(residues(d,m) for d in ds)
    if any((r+B)%m in R[1] and (r+C)%m in R[2] for r in R[0]):
        return True
    h = (0,B,C)
    for s in nonunit_squares(p,m):
        for j in range(3):
            r = ds[j]-h[j]*s
            if all((r+h[i]*s)%m in R[i] for i in range(3) if i!=j):
                return True
    return False

def add(P,T,B,C):
    if P is None: return T
    if T is None: return P
    x,y = P
    u,v = T
    if x==u and y==-v: return None
    m = ((3*x*x+2*(B+C)*x+B*C)/(2*y) if x==u else (y-v)/(x-u))
    w = m*m-(B+C)-x-u
    return w,m*(x-w)-y

good_primes = list(primerange(19,201))
legendre = {p:[0 if x==0 else (1 if pow(x,(p-1)//2,p)==1 else -1)
               for x in range(p)] for p in good_primes}

@lru_cache(None)
def complete4(t):
    _,b,c,d = t
    B,C = b*(d-c),c*(d-b)
    P = (F(b*c),F(b*c*d))
    cycle = [None]
    for _ in range(8):
        W = add(cycle[-1],P,B,C)
        if W is None: break
        cycle.append(W)
    else:
        return "positive rank",()
    tors = {add(T,W,B,C) for W in cycle
            for T in (None,(F(0),F(0)),(F(-B),F(0)),(F(-C),F(0)))}
    # All good primes tested exceed the Mazur bound 16 for torsion order.
    upper = 0
    for p in good_primes:
        assert B*C*(C-B)%p
        upper = gcd(upper,p+1+sum(legendre[p][x*(x+B)*(x+C)%p] for x in range(p)))
        if upper==len(tors): break
    if upper!=len(tors): return "torsion unresolved",()

    # Full rational 2-descent: the three squareclasses of x,x+B,x+C
    # multiply to 1, with odd valuations supported on pairwise differences.
    candidates = []
    for u in divisors_sf(B*C):
        for v in divisors_sf(B*(C-B)):
            w = u*v//gcd(u,v)**2
            if C*(C-B)%w==0:
                candidates.extend([(u,v,w),(-u,-v,w)])
    bad = sorted(factorint(2*B*C*(C-B)))
    for exponent in range(1,10):
        for p in bad:
            m = p**exponent
            if m>4096: continue
            candidates = [ds for ds in candidates if local(ds,B,C,p,m)]
        if len(candidates)==4: break
    assert len(candidates)>=4
    if len(candidates)!=4: return "rank unresolved",()
    # Four possibilities imply E(Q)/2E(Q) has size 4, hence rank 0.
    # X=bc*(A+dQ)/A gives Q/A=(X-bc)/(bcd). O accounts for A=0.
    sols = set()
    for W in tors:
        a,q = (F(0),F(1,b)) if W is None else (F(1),(W[0]-b*c)/(b*c*d))
        if q and all(square(a+i*q) for i in t):
            sols.add((a,q))
    return "complete",tuple(sorted(sols))

P5 = sorted({canon((0,*c)) for c in combinations(range(1,19),4)})
P4 = sorted({canon(t) for p in P5 for t in combinations(p,4)})
print("Quartet results:", Counter(complete4(t)[0] for t in P4),flush=True)

proven = {}
for p in P5:
    lists = []
    for t in combinations(p,4):
        u = canon(t)
        status,sols = complete4(u)
        if status!="complete": continue
        e = gcd(*(j-t[0] for j in t))
        b = t[0]
        if tuple((j-b)//e for j in t)!=u:
            b,e=t[-1],-e
        L = set()
        for a,q in sols:
            A,Q = a-b*q/e,q/e
            if not all(square(A+j*Q) for j in p): continue
            roots = [F(isqrt(x.numerator),isqrt(x.denominator)) for x in (A+j*Q for j in p)]
            D = lcm(*(x.denominator for x in roots))
            g = gcd(*(int(x*D) for x in roots))
            A,Q = A*(F(D,g)**2),Q*(F(D,g)**2)
            assert A.denominator==Q.denominator==1 and gcd(int(A),int(Q))==1
            L.add((int(A),int(Q)))
        lists.append(L)
    if lists:
        assert all(L==lists[0] for L in lists)
        proven[p]=lists[0]

print("Independently certified five-class lists:",len(proven),
      "by number of nonconstant points:",sorted(Counter(map(len,proven.values())).items()))
print("Certified counts by span:",sorted(Counter(p[-1] for p in proven).items()))
print("All certified nonempty lists:",[(p,sorted(L)) for p,L in proven.items() if L])
S=(0,2,5,8,19,21,30,37,38,43,48,55,56)
short={p for t in combinations(S,5) if (p:=canon(t))[-1]<=18}
assert short.isdisjoint(proven)
print("Verified surviving support:",S,"; its short classes:",sorted(short))
```
