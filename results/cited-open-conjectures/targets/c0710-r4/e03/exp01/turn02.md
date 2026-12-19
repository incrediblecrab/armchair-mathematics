```python
from itertools import combinations
from collections import Counter
from math import gcd, isqrt, prod

H = (0,1,4,10,11,14,17,28,32,43,47,51,52)
priority = [(0,11,14,17,32,47),(11,14,17,32,47,52)]
primes = (7,11,13,17,19,23,29,31,37,41,43)
# Beyond 17 the Weil lower bound eventually exceeds 8; include larger
# primes since extra known rational points can occupy the extra disks.
sq = {p:{i*i%p for i in range(1,p)} for p in primes}

def disks(S,p):
    if len({s%p for s in S}) != 6:
        return None
    return tuple(x for x in range(p) if prod(x+s for s in S)%p in sq[p])

counts = Counter()
first = {}
for S in combinations(H,6):
    for p in primes:
        xs = disks(S,p)
        if xs == ():
            counts[p] += 1
            first.setdefault(p,S)
print("curves with exactly the six branch and two infinity disks",sorted(counts.items()))
print("first example for each prime",sorted(first.items()))

def finite_nonbranch(S,B):
    # For even degree, testing the numerator of the homogenized sextic suffices.
    result = []
    mods = (64,63,65,11,17,19)
    tables = []
    for m in mods:
        squares = {i*i%m for i in range(m)}
        tables.append([frozenset(u for u in range(m)
                           if prod(u+s*v for s in S)%m in squares)
                       for v in range(m)])
    for v in range(1,B+1):
        tabs = [t[v%m] for t,m in zip(tables,mods)]
        for u in range(-B,B+1):
            if any(u%m not in t for m,t in zip(mods,tabs)):
                continue
            if gcd(u,v)!=1:
                continue
            n = prod(u+s*v for s in S)
            if n>0 and isqrt(n)**2==n:
                result.append((u,v,isqrt(n)))
    return result

for S in priority:
    pts = finite_nonbranch(S,650)
    print("S",S,"finite nonbranch (u,v,sqrt(F(u,v))), max(|u|,v)<=650",pts)
    for p in primes:
        xs = disks(S,p)
        if xs is None:
            continue
        known = {u*pow(v,-1,p)%p for u,v,_ in pts if v%p}
        missing = tuple(x for x in xs if x not in known)
        print(" p",p,"#C(Fp)",8+2*len(xs),
              "unoccupied nonbranch finite x disks",missing)
```
