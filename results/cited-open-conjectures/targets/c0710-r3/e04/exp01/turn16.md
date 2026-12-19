```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, lcm, prod
import sympy as sp

# Test the remaining SAT patterns for isogenous four-hit quotients of
# ANY degree, not only identical models or square-degree isogenies.
# A finite trace match is only a target. Certify degree 2 or 3 by Vélu.
# No slope list or negative SAT clause is inferred from trace matches.
live=[
 (0,1,11,13,20,29,30,37,45,48,51,52,56),
 (0,4,10,14,23,26,28,37,45,48,50,51,52),
 (0,10,11,12,23,26,30,37,41,45,48,50,51),
 (0,2,5,11,19,23,26,36,45,48,54,55,56),
 (0,4,5,14,22,27,30,36,48,50,53,55,56),
 (0,3,5,7,22,25,26,27,41,49,51,55,56),
 (0,3,5,10,19,25,26,29,44,48,54,55,56),
 (0,1,2,15,19,22,25,35,44,48,51,54,56)]
known={(0,1,4,7,8),(0,1,2,5,9),(0,1,2,4,10),(0,1,7,8,16),(0,1,8,10,16),
       (0,2,7,8,16),(0,1,9,17,18),(0,2,3,4,18),(0,2,4,9,18),(0,3,4,10,18),(0,6,8,9,18),
       (0,4,7,10,14),(0,1,2,4,8),(0,2,3,4,8),(0,3,4,6,12),(0,5,6,7,12),
       (0,5,7,9,14),(0,1,3,7,15),(0,3,8,13,16),(0,7,9,11,18),
       (0,2,4,5,8),(0,2,12,20,27),(0,2,23,32,48),(0,20,24,27,56),(0,7,13,31,52),
       (0,1,2,5,8),(0,1,4,10,12),(0,2,3,6,12),(0,3,6,8,15),(0,1,2,10,18),
       (0,2,9,10,18),(0,3,8,12,18),(0,4,8,13,18),(0,5,9,10,18)}
def canon(J):
    a=J[0]; g=gcd(*(z-a for z in J))
    U=tuple((z-a)//g for z in J)
    return min(U,tuple(U[-1]-z for z in U[::-1]))
def sq(x): return x>=0 and isqrt(x)**2==x
@lru_cache(None)
def fac(n): return tuple((int(p),int(e)) for p,e in sp.factorint(n).items())
@lru_cache(None)
def normalize(h,k):
    g=prod(p**(e//2) for p,e in fac(gcd(h,k)))
    return h//g**2,k//g**2
@lru_cache(None)
def curve(u,v,w): return normalize(w*(v-u),u*(w-v))
def model(J): return curve(*(x-J[0] for x in J[1:]))
def oddrad(E):
    h,k=E
    return prod(p for p,_ in fac(h*k*(h+k)) if p!=2)
@lru_cache(None)
def chi(p):
    R={i*i%p for i in range(1,p)}
    return tuple(0 if not n else 1 if n in R else -1 for n in range(p))
@lru_cache(None)
def trace(p,h,k):
    C=chi(p)
    return -sum(C[x*(x+h)*(x-k)%p] for x in range(p))
@lru_cache(None)
def signature(E):
    h,k=E
    # At odd p the integral model is minimal: the root differences
    # have no common p². Bad odd primes are exactly those in oddrad(E).
    # Bad reduction and good-prime traces are invariant under Q-isogeny.
    D=oddrad(E)
    return (D,*(trace(p,h%p,k%p) for p in (3,5,7,11,13,17,19,23,29,31) if D%p))
@lru_cache(None)
def distinguish(E,T):
    h,k=E; H,K=T
    for p in map(int,sp.primerange(37,302)):
        if h*k*(h+k)*H*K*(H+K)%p==0: continue
        if trace(p,h%p,k%p)!=trace(p,H%p,K%p): return p
    return 0
def from_roots(R):
    a,b,c=sorted(map(F,R))
    h,k=b-a,c-b
    m=lcm(h.denominator,k.denominator)
    return normalize(int(h*m*m),int(k*m*m))
X=sp.Symbol("X")
@lru_cache(None)
def velu(E):
    h,k=E; roots=(-h,0,k); A=h-k; B=-h*k
    out={}
    for r in roots:
        s,t=[r-i for i in roots if i!=r]
        a,b=s+t,s*t
        if sq(b): out[from_roots((0,a-2*isqrt(b),a+2*isqrt(b)))]=(2,r)
    # A rational cyclic 3-kernel has x-coordinate in Q, even if its
    # two generators are conjugate rather than individually rational.
    for z in sp.polys.polytools.ground_roots(3*X**4+4*A*X**3+6*B*X**2-B*B,X):
        z=F(int(z.p),int(z.q))
        assert z not in roots
        images=[3*r-2*z+2*F(3*r*r+2*A*r+B,z-r) for r in roots]
        out[from_roots(images)]=(3,str(z))
    return out

# Recover the rank-zero four-shape filter using the independently
# established census: 232 rank zero, all 11,754 others positive.
# Every positive-rank mark used below has an explicit nontorsion point.
def screen(I):
    _,u,v,w=I
    r=(-v*w,-u*w,-u*v); A=-sum(r); B=sum(s*t for s,t in combinations(r,2))
    X=(u+v+w)**2-4*A; Y=-8*u*v*w-(u+v+w)*X
    return not Y or any((3*X*X+8*A*X+16*B)**2==(16*A+8*X+T)*Y*Y
                        for T in (4*X,*(16*t for t in r)))
def inf(E,x):
    h,k=E
    for _ in range(3):
        a,b=x.numerator,x.denominator
        den=4*a*b*(a+h*b)*(a-k*b)
        if not den: return False
        x=F((a*a+h*k*b*b)**2,den)
    return bool(3*x**4+4*(h-k)*x**3-6*h*k*x*x-(h*k)**2)
@lru_cache(None)
def point(E):
    h,k=E
    extra={(2208,1):F(338,289),(2808,1):F(-249696,5329)}
    if E in extra:
        x=extra[E]; y=x*(x+h)*(x-k)
        assert sq(y.numerator) and sq(y.denominator) and inf(E,x)
        return True
    D=[1]
    for p,e in fac(h*k): D += [p*d for d in D]
    for b in range(1,16):
        v=b*b
        for d in D:
            if gcd(d,b)>1: continue
            for j in range(1,isqrt(65000//d)+1):
                if gcd(j,b)>1: continue
                a=d*j*j
                for n in (a,-a):
                    if sq(n*(n+h*v)*(n-k*v)) and inf(E,F(n,v)): return True
    return False
four={canon((0,*c)) for c in combinations(range(1,57),3)}
zero={model(I) for I in four if screen(I) and not point(model(I))}
assert sum(model(I) in zero for I in four)==232

inc=defaultdict(set)
for idx,P in enumerate(live):
    for J in combinations(P,5): inc[canon(J)].add(idx)
real=defaultdict(set)
# Only prioritize positive examples with these small primitive differences;
# absence from this list has no arithmetic meaning.
for q in range(1,361):
    for a in range(1,q+1):
        if gcd(a,q)!=1: continue
        H=[n for n in range(57) if sq(a+n*q)]
        for J in combinations(H,5):
            g=gcd(*(i-J[0] for i in J))
            V=tuple((i-J[0])//g for i in J); I=canon(J)
            l=F(g*q,a+J[0]*q)
            if I!=V: l=-l/(1+I[-1]*l)
            real[I].add(l)
counts=Counter(); pairs=defaultdict(list)
for c in combinations(range(1,57),4):
    if gcd(*c)!=1: continue
    I=(0,*c)
    if I>tuple(I[-1]-x for x in I[::-1]) or I in known: continue
    J=list(combinations(I,4)); E=[model(j) for j in J]
    if any(e in zero for e in E): continue
    counts["uncut seeds"]+=1
    sig=[signature(e) for e in E]
    for s,r in combinations(range(5),2):
        es,er=E[s],E[r]
        if es==er or sig[s]!=sig[r]: continue
        counts["unequal trace-compatible pairs through 31"]+=1
        if distinguish(es,er): continue
        cert=velu(es).get(er)
        if cert is None:
            cert=velu(er).get(es)
            if cert is not None:
                pairs[I].append((cert,J[r],J[s],er,es)); continue
        pairs[I].append((cert,J[s],J[r],es,er))
print("census",dict(counts))
print("unequal-model pairs surviving through 301, by certified isogeny degree",
      dict(Counter(c[0] if c else "trace match only" for L in pairs.values() for c,*_ in L)))
print("distinct remaining isogenous-candidate seeds; short; sample realized",
      len(pairs),sum(I[-1]<=18 for I in pairs),sum(I in real for I in pairs))
for n,P in enumerate(live):
    S=sorted((I for I in pairs if n in inc.get(I,())),key=lambda I:(I not in real,I[-1],I))
    print("live witness",n,P,"new seed targets",len(S),"first",
          [(I,pairs[I][0],tuple(map(str,sorted(real.get(I,()))))) for I in S[:5]])
priority=sorted(pairs,key=lambda I:(not (I in inc and I in real),I not in inc,
                                     I not in real,I[-1],I))
print("priority seeds with quotient maps",
      [(I,pairs[I][:2],sorted(inc.get(I,())),tuple(map(str,sorted(real.get(I,())))))
       for I in priority[:12]])
print("first short realized targets",
      [(I,pairs[I][0],tuple(map(str,sorted(real[I]))))
       for I in sorted(pairs,key=lambda I:(I[-1],I)) if I in real and I[-1]<=18][:12])
print("No cuts from this survey: even a certified isogeny does not certify the seed's rational slopes.")
```
