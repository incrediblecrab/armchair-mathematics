```python
from collections import Counter, defaultdict
from bisect import bisect_left
from itertools import permutations
from math import factorial
from importlib.util import find_spec
from ctypes.util import find_library

def add_cells(mu):
    for i in range(len(mu)):
        if i == 0 or mu[i-1] > mu[i]:
            yield i, mu[:i] + (mu[i]+1,) + mu[i+1:]
    yield len(mu), mu + (1,)

def brute(t):
    counts = Counter()
    for perm in permutations(range(t)):
        tails = []
        for x in perm:
            i = bisect_left(tails, x)
            if i == len(tails):
                tails.append(x)
            else:
                tails[i] = x
        counts[len(tails)] += 1
    return counts

f = {(1,): 1}
shape_checks = width_checks = nonremovable = 0
lo_eq, hi_eq = Counter(), Counter()
for t in range(1, 37):
    p, a, b = Counter(), Counter(), Counter()
    for mu, v in f.items():
        p[mu[0]] += v*v
        for i, lam in add_cells(mu):
            (b if i else a)[lam] += v
    if t <= 8:
        assert p == brute(t)
    fn = {lam: a[lam]+b[lam] for lam in a.keys() | b.keys()}
    assert sum(v*v for v in fn.values()) == factorial(t+1)
    pn, aa, fb, bb = (Counter() for _ in range(4))
    for lam, v in fn.items():
        k = lam[0]
        removable = len(lam) == 1 or k > lam[1]
        assert bool(a[lam]) == removable
        nonremovable += not removable
        pn[k] += v*v
        aa[k] += a[lam]**2
        fb[k] += v*b[lam]
        bb[k] += b[lam]**2
    for mu, v in f.items():
        edges = list(add_cells(mu))
        assert sum(fn[lam] for i, lam in edges) == (t+1)*v
        assert fn[edges[0][1]] >= v and b[edges[-1][1]] >= v
        shape_checks += 1
    for k in range(t+3):
        e = pn[k]-p[k-1]
        assert aa[k] == p[k-1] and e == 2*fb[k]-bb[k]
        assert fb[k] <= t*p[k] and bb[k] >= p[k]
        assert k*p[k] <= e <= (2*t-1)*p[k]
        if p[k]:
            width_checks += 1
            if e == k*p[k]:
                lo_eq["k=1" if k == 1 else "other"] += 1
            if e == (2*t-1)*p[k]:
                hi_eq["k=t" if k == t else "other"] += 1
        else:
            assert e == 0
    f = fn
print("t=1..36: parent checks, nonremovable child checks, supported width checks:",
      shape_checks, nonremovable, width_checks)
print("lower and upper equalities:", dict(lo_eq), dict(hi_eq))
print("gap degrees by m:",
      {m:list(range(13, 3*m-4)) for m in range(2,11)})
print("available exact-arithmetic backends:",
      {s: bool(find_spec(s)) for s in ("flint", "gmpy2")},
      {s: find_library(s) for s in ("flint", "gmp")})
```
