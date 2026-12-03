```python
from math import gcd, isqrt
from collections import Counter
from functools import lru_cache
from itertools import combinations
from sympy import factorint

# For (0,b,c,b+c), shift the curve coordinate to z=x+bc.
# E: z(z+b^2)(z+c^2); the direction required by the support has z>bc.
@lru_cache(None)
def primes(n):
    return tuple(map(int, factorint(n)))

@lru_cache(None)
def classes(n):
    ds = [1]
    for p in primes(n):
        ds += [p*d for d in ds]
    return tuple(ds)

@lru_cache(None)
def local_tables(p, m):
    sq = bytearray(m)
    for t in range(m):
        sq[t*t % m] = 1
    return (sq, [(t*t % m, pow(t,4,m)) for t in range(m)],
            [(t*t % m, pow(t,4,m)) for t in range(0,m,p)])

def locally_possible(D,A,B,p,m):
    # Primitive solutions have v a unit, or u a unit and p|v.
    # Divide by that unit's fourth power before checking.
    s,ts,ps = local_tables(p,m)
    C,A,D = (B//D)%m,A%m,D%m
    return (any(s[(D*t4+A*t2+C)%m] for t2,t4 in ts)
            or any(s[(C*t4+A*t2+D)%m] for t2,t4 in ps))

def upper_image(A,B,bad,positive_only):
    mods = [(2,256)] + [(p,p*p) for p in bad if p!=2]
    mods += [(2,4096)] + [(p,p**3) for p in bad if 2<p<=13]
    ds = classes(B)
    if not positive_only:
        ds = ds + tuple(-d for d in ds)
    return tuple(d for d in ds if all(locally_possible(d,A,B,p,m)
                                       for p,m in mods))

forbidden = set()
ranks = Counter()
exceptional = []
for b in range(1,28):
    for c in range(b+1,57-b):
        if gcd(b,c)!=1:
            continue
        A,B = b*b+c*c,(b*c)**2
        Bdual = (c*c-b*b)**2
        bad = primes(2*b*c*(c*c-b*b))
        I = upper_image(A,B,bad,False)
        J = upper_image(-2*A,Bdual,bad,True)
        size = len(I)*len(J)
        assert size>=4
        ranks[size] += 1
        if size!=4:
            continue
        # The eight evident points have z in {0,-b²,-c²,bc,-bc,infinity}.
        # Mazur: extra torsion would require halving an order-four point.
        # Only z=bc can halve, and only if all three differences are squares.
        if all(isqrt(t)**2==t for t in (b*c,b*(b+c),c*(b+c))):
            exceptional.append((b,c))
        else:
            forbidden.add((b,c))

print("primitive symmetric types by product of descent image upper bounds:", sorted(ranks.items()))
print("rank-zero exceptions requiring an extra torsion check:", exceptional)
print("certified forbidden types:", len(forbidden))
print("hex masks (entry b-1 has bit c set iff (0,b,c,b+c) is forbidden):")
print([hex(sum(1<<c for a,c in forbidden if a==b)) for b in range(1,28)])
S=(0,1,3,9,14,22,27,34,42,47,53,55,56)
hits=[]
for i,j,k,l in combinations(S,4):
    b,c = j-i,k-i
    h=gcd(b,c)
    if l-i==b+c and (b//h,c//h) in forbidden:
        hits.append((i,j,k,l))
print("certified obstructions in the supplied support:",hits)
```
