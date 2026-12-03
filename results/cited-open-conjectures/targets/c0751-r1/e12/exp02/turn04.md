```python
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
from math import lcm, prod
import sympy as sp

# Seek three prescribed radii at c=1, valid simultaneously for every prime
# in the family. A nonzero center coefficient cannot make all three nonsingle
# unless one is a Hadamard mate of the other two: 2*v^2=(r +/- t)^2 mod p.
radii = {F(1): None}  # endpoints 0,2 are squares for p=15 mod 16
for d in range(2, 11):
    for n in range(1, d):
        t = F(n,d)
        u = (1-t*t+2*t)/(1+t*t)
        v = (1-t*t-2*t)/(1+t*t)
        r = u*u-1
        assert r > 0 and 1-r == v*v
        radii[r] = (abs(u),abs(v))

@lru_cache(None)
def prime_divisors(n):
    return set(sp.factorint(abs(n)))

def certificate(triple):
    den = lcm(*(x.denominator for x in triple))
    a = [int(x*den) for x in triple]
    nonzero = [den, *a]
    mate = []
    for i,j in combinations(range(3),2):
        k = 3-i-j
        nonzero.extend([a[i]+a[j],a[i]-a[j]])
        mate.extend([(a[i]+sgn*a[j])**2-2*a[k]**2 for sgn in (1,-1)])
    assert all(nonzero+mate)
    primes = set().union(*(prime_divisors(n) for n in nonzero+mate))
    return den, a, mate, sorted(primes), tuple(p for p in sorted(primes) if p%16==15)

ordered = sorted(radii, key=lambda x:(x.denominator,x.numerator))
best = None
for ra, rb in combinations(ordered[1:],2):
    triple = (F(1),ra,rb)
    cert = certificate(triple)
    bad = cert[-1]
    key = (len([p for p in bad if p>=79]),len(bad),max(x.denominator for x in triple))
    if best is None or key < best[0]:
        best = (key,triple,cert)
    if not bad:
        break
_,triple,(den,a,mate,primes,bad)=best
print("universal trial triple:", [str(x) for x in triple])
print("square roots of 1+r and 1-r (except r=1):", [tuple(map(str,radii[x])) for x in triple[1:]])
print("common denominator, integer radii, six non-mate certificates:",den,a,mate)
print("all possible bad prime divisors:",primes,"in family:",bad)

def rep(x,p): return min(x%p,(-x)%p)
def good(T,p):
    return all(((T[i]+sgn*T[j])**2-2*T[3-i-j]**2)%p
               for i,j in combinations(range(3),2) for sgn in (1,-1))
for p in sorted(set(bad)|{31,47,79,127,191,239,271,367,431,479,719,1151}):
    I = {i*i%p for i in range(p)}
    R = [r for r in range(1,(p+1)//2) if (1-r)%p in I and (1+r)%p in I]
    if p in bad:
        T = next((t for t in combinations(R,3) if good(t,p)),None)
    else:
        T = tuple(rep(x*pow(den,-1,p),p) for x in a)
    assert T and len(set(T))==3 and set(T)<=set(R) and good(T,p)
    U = tuple(rep(4*r,p) for r in T)
    assert good(U,p) and all((4-r)%p in I and (4+r)%p in I for r in U)
    print("p, witness radii at centers 1 and 4:",p,T,U)
```
