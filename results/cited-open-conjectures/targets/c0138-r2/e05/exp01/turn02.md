```python
from pathlib import Path
from importlib import metadata
from functools import lru_cache
from bisect import bisect_right
from math import gcd
from shutil import which
import re
from sympy import integer_nthroot, primerange

# Look for a packaged copy or a task-data mount, without using the network.
name = re.compile(r"^(?:(?:allcurves|allgens|allbsd|curvedata|ec_curvedata|ell)[._]?\d|(?:ecdata|cremona|elliptic_curves|ellcurves|elldata)(?:$|[._-]))", re.I)
matches = set()
for dist in metadata.distributions():
    for f in dist.files or ():
        if name.match(f.name) and not str(f).endswith((".py", ".pyc", ".so")):
            matches.add(str(dist.locate_file(f)))
for base in map(Path, ("/mnt/data", "/data", "/datasets", "/usr/share/gap/pkg",
                       "/usr/local/share/gap/pkg", "/usr/share/sagemath",
                       "/usr/local/share/sagemath")):
    if base.is_dir():
        for pattern in ("*cremona*", "*ecdata*", "*ellcurv*", "allcurves*", "curvedata*",
                        "ell[0-9]*", "*/allcurves", "*/curvedata"):
            matches.update(str(p) for p in base.glob(pattern))
print("Additional public data matches:", len(matches), sorted(matches)[:30])
print("Native arithmetic tools:", {n: which(n) for n in ("g++", "clang++", "factor")})

# Size an offline reconstruction of the SAME conductor-limited search.
# Every odd prime in the primitive gaps makes j nonintegral there, so
# rad(a*b*c) <= 2*500000. Split on rad(U)<=J or rad(a)*rad(T)<=10^6/J.
C = 10**6
limit = 4000
primes = list(primerange(2, limit+1))
support = {1: ()}
for p in primes:
    support.update({r*p: ps+(p,) for r, ps in list(support.items()) if r*p <= limit})
rs = sorted(support)

for H in (10**30, 10**42, 10**60):
    ep = H.bit_length()-1
    powers = {}
    for p in primes:
        v, L = p, []
        while v <= H:
            L.append(v)
            v *= p
        powers[p] = L

    @lru_cache(None)
    def count(ps, cap):
        if not ps:
            return int(cap >= 1)
        if len(ps) == 1:
            return bisect_right(powers[ps[0]], cap)
        p = ps[-1]
        return sum(count(ps[:-1], cap//v) for v in powers[p][:bisect_right(powers[p], cap)])

    roots = [int(integer_nthroot(H, s)[0]) for s in range(4, ep+1)]
    nU = {r: count(support[r], H) for r in rs}
    # For a hit a^3 < M^(2-6/s) <= H^2, even before using p, q and k.
    amax = int(integer_nthroot(H*H, 3)[0])
    nA = {r: count(support[r], amax) for r in rs}
    nT = {r: sum(count(support[r], h) for h in roots if h >= r)
          for r in rs if r > 1}
    for J in (250, 500, 1000, 2000):
        B = C//J
        pairs = sum(nT[t]*sum(nA[a] for a in rs[:bisect_right(rs, B//t)] if gcd(a,t)==1)
                    for t in rs if 1 < t <= B)
        print("height, J, small-rad U count, upper bound on complementary (s,T,a) pairs:",
              H, J, sum(nU[r] for r in rs if 1 < r <= J), pairs, flush=True)
    count.cache_clear()
```
