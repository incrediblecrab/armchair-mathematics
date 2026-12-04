```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt
import numpy as np
from sympy import factorint

# The equal-height method also works if two different quartet curves
# map by rational 2-isogenies to the same rank-one elliptic curve:
# canonical heights on both sides are multiplied by exactly 2.
# Enumerate these common targets, and identify which remaining five-
# patterns admit an effective bounded-height search on a rank-one curve.
qbits = int("7a4c80d60a14d84e8a061083d1f025f3ec1138ec7c0058064884329a2e19680e2c98b85e2cf5e2b1046f982b231e0a3aa6eaaf4a9878f55d59f74da39febf",16)
qbits |= int("80000000001000000000000000400000000000000000000000000000000000000000000040000000000000000000000000",16)
four=set(); j=0
for d in range(3,57):
    for b,c in combinations(range(1,d),2):
        if gcd(b,c,d)!=1: continue
        A,B=b*(d-c),c*(d-b)
        k=(d-b-c)**2
        if k:
            n=(k*k-16*A*B)**2
            e=16*k*(k+4*A)*(k+4*B)
            if n and 4*n!=k*e: continue
        if qbits>>j&1:four.add((b,c,d))
        j+=1
assert j==499 and len(four)==235
completed={
 (0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
 (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
 (0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,7,9,11,18),(0,5,6,7,12),
 (0,3,8,13,16),(0,4,7,10,14),(0,5,7,9,14),(0,1,6,11,12),(0,1,3,7,15)}
priority=[
 (0,3,4,10,13),(0,1,4,10,14),(0,1,2,11,12),(0,1,6,12,13),
 (0,1,2,5,7),(0,1,5,12,13),(0,1,2,12,13),(0,1,4,11,14),
 (0,1,4,12,13),(0,1,5,11,12),(0,1,7,10,12),(0,3,4,10,14),
 (0,3,4,10,15),(0,1,2,11,15),(0,1,4,10,11),(0,1,10,11,14),
 (0,1,11,12,15),(0,2,11,12,15),(0,2,5,12,15),(0,1,2,5,12),
 (0,1,5,11,15),(0,1,3,6,8),(0,1,5,12,16),(0,3,6,13,16),
 (0,2,3,7,11),(0,1,2,5,15),(0,2,3,4,14),(0,1,4,6,11)]

@lru_cache(None)
def fac(n):
    return tuple((int(p),int(e)) for p,e in factorint(abs(n)).items())
@lru_cache(None)
def ds(n):
    a=[1,-1]
    for p,e in fac(n):a += [p*v for v in a]
    return a
@lru_cache(None)
def residues(p,m):
    r=np.arange(m,dtype=np.int64)**2 % m
    s=np.zeros(m,dtype=bool);s[r]=True;v=r[::p]
    return r*r%m,r,v*v%m,v,s
@lru_cache(None)
def image(a,b):
    ps={p for n in (b,a*a-4*b) for p,e in fac(n) if 2<p<=97}
    out=[]
    for D in ds(b):
        if D<0 and b>0 and (a<=0 or a*a<4*b):continue
        for p,m in [(2,256)]+[(p,p*p) for p in sorted(ps)]:
            u4,u2,v4,v2,s=residues(p,m)
            e,f,g=D%m,a%m,(b//D)%m
            if not (s[(e*u4+f*u2+g)%m].any() or s[(e+f*v2+g*v4)%m].any()):break
        else:out.append(D)
    return tuple(out)
@lru_cache(None)
def bound(A,B):
    cert=[]
    for h in (0,-A,-B):
        r,s=[h-i for i in (0,-A,-B) if i!=h]
        a,b=r+s,r*s
        I=image(a,b);J=image(-2*a,a*a-4*b)
        cert.append(((len(I)*len(J)).bit_length()-3,a,b,I,J))
    return min(cert)

def primitive(M):
    g=gcd(*M)
    return tuple(v//g for v in M)
def scale(A,B):
    s=1
    for p,e in fac(gcd(A,B)):s*=p**(e//2)
    return (A//(s*s),B//(s*s)),s
@lru_cache(None)
def projection(T):
    h=T[0];b,c,d=(v-h for v in T[1:])
    E,s=scale(b*(d-c),c*(d-b))
    return E,primitive((b*c*(h+d),b*c,s*s*h,s*s))
@lru_cache(None)
def neighbors(E):
    A,B=E;roots=(0,-A,-B);out=[]
    for h in roots:
        u,v=[h-r for r in roots if r!=h]
        a,b=u+v,u*v
        if b<=0 or isqrt(b)**2!=b:continue
        # The codomain has roots 0, a +/- 2sqrt(b). A codomain with
        # only one rational order-2 point cannot join two nonisomorphic
        # endpoints, since it has only one outgoing rational 2-isogeny.
        r=sorted((0,a-2*isqrt(b),a+2*isqrt(b)),reverse=True)
        M,s=scale(r[0]-r[1],r[0]-r[2])
        # x_M=((x_E-h)+a+b/(x_E-h)-r[0])/s^2
        out.append((M,(h,a,b,r[0],s)))
    return tuple(out)
def excluded_quartet(T):
    h=T[0];g=gcd(*(i-h for i in T[1:]))
    return tuple((i-h)//g for i in T[1:]) in four
def constant_nontorsion(T):
    b,c,d=(v-T[0] for v in T[1:])
    A,B=b*(d-c),c*(d-b)
    u=(d-b-c)**2
    if not u:return False
    n=(u*u-16*A*B)**2
    e=16*u*(u+4*A)*(u+4*B)
    return bool(n and 4*n!=u*e)

census=Counter(); pairs=Counter(); new={}; best={}; allcurves=set()
for r in combinations(range(1,19),4):
    S=(0,)+r
    if gcd(*r)!=1 or S>tuple(S[-1]-i for i in reversed(S)) or S in completed:continue
    quartets=list(combinations(S,4))
    if any(excluded_quartet(T) for T in quartets):continue
    items=[(T,*projection(T)) for T in quartets]
    allcurves.update(E for T,E,M in items)
    ranks=[bound(*E)[0] for T,E,M in items]
    census[min(ranks),ranks.count(1)]+=1
    options=[]
    for (T,E,M),ub in zip(items,ranks):
        if ub<=1 and constant_nontorsion(T):
            options.append((max(E),sum(E),E,T,M))
    if options:best[S]=min(options)
    for (T,E,MT),(U,H,MU) in combinations(items,2):
        if E==H:continue
        for V,iso in neighbors(E):
            for W,psi in neighbors(H):
                if V!=W:continue
                ub=min(bound(*E)[0],bound(*H)[0],bound(*V)[0])
                pairs[ub]+=1
                row=(ub,max(V),T,E,MT,iso,U,H,MU,psi,V)
                if S not in new or row<new[S]:new[S]=row
print("Primitive reflection representatives after the certified four- and five-pattern lists:",
      sum(census.values()))
print("(best rank upper bound, number of rank-upper-bound-one projections):",sorted(census.items()))
print("Distinct quartet elliptic models:",len(allcurves),
      "five-patterns with certified rank-one projection and explicit nontorsion seed:",len(best))
print("Two projections to a common 2-isogenous neighbor: pairs by rank upper bound",sorted(pairs.items()),
      "distinct five-patterns by best bound",sorted(Counter(v[0] for v in new.values()).items()))
for S,v in sorted(new.items(),key=lambda z:(z[1][:2],z[0])):
    print("COMMON TARGET",S,"(rank upper bound,max target coefficient,T,E,M_T,phi,U,H,M_U,psi,target)",v)
print("Highest-coverage classes | chosen rank-one (A,B) | quartet | x(t) Mobius coefficients:")
for S in priority:
    print(S,best[S][2:] if S in best else "no certified seeded rank-one projection")
```
