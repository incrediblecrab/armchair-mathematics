```python
from pathlib import Path
from shutil import which
from math import gcd, prod
from fractions import Fraction
from functools import lru_cache
from collections import Counter
from sympy import primerange

# Check additional local formats that can supply individual curves or torsion points.
for base, pats in [
    (Path.cwd(), ("**/allgens.*", "**/allcurves.*", "**/allbsd.*", "**/curvedata.*",
                  "**/ec_curvedata*", "**/ell[2-4][0-9][0-9]*", "**/*ecdata*")),
    (Path("/var/cache/apt/archives"), ("pari-elldata*.deb", "sagemath-database-cremona*.deb")),
    (Path("/usr/share/gap/pkg"), ("*Cremona*", "*ecdata*")),
]:
    if base.is_dir():
        for pat in pats:
            for f in base.glob(pat):
                print("possible data:", f)
print("compilers:", {n: which(n) for n in ("g++", "clang++")}, flush=True)

# Offline conductor-indexed reconstruction, not a close-power search.
# For normalized roots (-a,0,b), j=256*(a*a+a*b+b*b)^3/(a*b*c)^2.
# Every odd prime of abc has v(j)<0, hence divides the conductor of EVERY twist.
# Thus the odd radical r divides some N in [200000,499999], in particular r<=499999.
# Start with ALL such root configurations having <=2 odd gap primes, up to height H.
H = 10**40
LIMIT = 499999
primes = list(map(int, primerange(3, LIMIT+1)))
seen = {}
cores = Counter()
stats = Counter()

@lru_cache(maxsize=2048)
def powers(p):
    z, out = p, []
    while z <= H:
        out.append(z)
        z *= p
    return tuple(out)

def exact_support(n, ps):
    if n < 2:
        return False
    for p in ps:
        if n % p:
            return False
        while n % p == 0:
            n //= p
    return n == 1

def record(x, y, ps):
    a, b = sorted((x, y))
    c = a+b
    if a == b or c > H:
        return
    R = prod(ps)
    if c <= 10**9 or (R <= 200000 and c <= 10**30):
        return
    stats["outside configurations", len(ps)-1] += 1
    if b*b > R**3:
        seen[a,b,c] = ps

# If there is exactly one odd gap prime, one gap is 1 and the other
# two entries are a power of 2 and a power of that prime.
for p in primes:
    cores[1] += 1
    for x in powers(p):
        for y in (x-1, x+1):
            if y >= 2 and y <= H and y & (y-1) == 0:
                record(1, min(x,y), (2,p))

# With three gap primes, a configuration containing 1 has a singleton
# support opposite a two-prime support. Otherwise all supports are singletons.
for i, p in enumerate(primes):
    if p*p >= LIMIT:
        break
    for j in range(i+1, len(primes)):
        t = primes[j]
        if p*t > LIMIT:
            break
        cores[2] += 1
        ps = (2,p,t)
        lower = 10**30 if 2*p*t <= 200000 else 10**9
        for base, rem in ((2,(p,t)), (p,(2,t)), (t,(2,p))):
            m = prod(rem)
            for x in powers(base):
                if x < lower:
                    continue
                for y in (x-1,x+1):
                    if y <= H and y % m == 0 and exact_support(y, rem):
                        record(1,min(x,y),ps)
        for x in powers(p):
            for y in powers(t):
                if x+y <= lower:
                    continue
                z = x+y
                if z <= H and z & (z-1) == 0:
                    record(x,y,ps)
                z = abs(x-y)
                if z >= 2 and z & (z-1) == 0:
                    record(z,min(x,y),ps)

print("necessary conductor cores by odd prime count:", sorted(cores.items()))
print("outside-window configurations by odd prime count:", sorted(stats.items()))
print("distinct radical-screen triples in conductor-support superset:", len(seen))
pure, eligible, wins = set(), [], []
for (a,b,c), ps in sorted(seen.items()):
    print("screen:", (a,b,c), "rad =", prod(ps))
    def valuations(n):
        ex = {}
        for l in ps:
            while n % l == 0:
                n //= l
                ex[l] = ex.get(l,0)+1
        assert n == 1
        return ex
    for A,T in ((b,c),(c,b)):
        fa, ft = valuations(A), valuations(T)
        g = gcd(*fa.values())
        for s in range(4,g+1):
            if g % s:
                continue
            pure.add((a,b,c))
            p = prod(l**(e//s) for l,e in fa.items())
            q = prod(l**(e//s) for l,e in ft.items())
            k = T//q**s
            if k < 2 or p*q <= 1 or gcd(p,k*q) != 1:
                continue
            P = a*p*k*q
            row = (Fraction(b*b,P**3), p,q,k,s,A-T,b*b-P**3)
            eligible.append(row)
            if row[-1] > 0:
                wins.append(row)
print("pure-power triples:", len(pure), "eligible presentations:", len(eligible))
print("best eligible:", max(eligible, default=None), "positive certificates:", wins)
```
