```python
from itertools import combinations_with_replacement
from functools import lru_cache
from fractions import Fraction
from math import isqrt

S = 10**30

@lru_cache(None)
def weight(d, e):
    return isqrt(S*S // (d*e))  # floor(S/sqrt(d*e))

def clique(groups):
    # Contribution of two copies of a clique, rounded down edge by edge.
    total = 0
    for i, (d, n) in enumerate(groups):
        total += n*(n-1)*weight(d, d)
        for e, h in groups[:i]:
            total += 2*n*h*weight(d, e)
    return total

@lru_cache(None)
def theta_interval(k, r, s):
    z = k-r-s
    lo, hi = (z+max(r,s))*S, k*S
    def p(x):
        return x*x*(x-k*S) + r*s*S*S*(x+z*S)
    assert p(lo) < 0 < p(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if p(mid) <= 0:
            lo = mid
        else:
            hi = mid
    return lo, hi

def certificate(k, r, s, counts):
    z = k-r-s
    cols = [(t, n, k-1-r+2*t.bit_count())
            for t, n in enumerate(counts) if n]
    rows = [sum(n for t,n,d in cols if (t >> i) & 1) for i in range(r)]
    X = [(k-1-s+2*h, 1) for h in rows]
    Y = [(d, n) for t,n,d in cols]
    Z = [(k-1, z)]
    Rlo = clique(X+Z) + clique(Y+Z) - clique(Z)
    Rlo += 4*sum(n*weight(e,d) for i,(e,_) in enumerate(X)
                 for t,n,d in cols if (t >> i) & 1)
    m = k*(k-1)-2*r*s+4*sum(rows)
    tlo, thi = theta_interval(k,r,s)
    return Rlo, Rlo-thi, Rlo+m-tlo

def interval(a, b):
    # Outward rounding to a shorter rational interval.
    T = 10**12
    return f"[{a*T//S}, {-((-b*T)//S)}] / {T}"

classes = filter_misses = 0
worst = Fraction(0)
worst_arg = None
for k in range(3, 33):
    best_lo = best_hi = arg = None
    checked = 0
    for r in range(1, (k-1)//2+1):
        if k > 9 and r > 2:
            break
        for s in range(r, k-r):
            types = range(1 << r)
            for cols in combinations_with_replacement(types, s):
                if cols[-1] == 0:
                    continue
                counts = tuple(cols.count(t) for t in types)
                Rlo, glo, ghi = certificate(k,r,s,counts)
                checked += 1
                filter_misses += k*(k*S-Rlo) > r*s*S
                if k*(k*S-Rlo)*worst.denominator > worst.numerator*r*s*S:
                    worst = Fraction(k*(k*S-Rlo), r*s*S)
                    worst_arg = k,r,s,counts
                if best_lo is None or glo < best_lo:
                    best_lo = glo
                if best_hi is None or ghi < best_hi:
                    best_hi, arg = ghi, (r,s,k-r-s,counts)
                if ghi < 0:
                    print("COUNTEREXAMPLE:", k,r,s,counts,
                          "gap interval:", Fraction(glo,S), Fraction(ghi,S))
                    raise SystemExit
    classes += checked
    if k in (3,8,9,16,24,32):
        print("k, classes, minimum gap interval, upper-end witness:",
              k, checked, interval(best_lo,best_hi), arg)
print("Total column-type classes:", classes, "uncertified by rs/k filter:", filter_misses)
print("Upper bound on largest k(k-R)/(rs):", worst, "at", worst_arg)

for k in (100, 10**4, 10**6):
    for s in (1, k-2):
        Rlo, glo, ghi = certificate(k,1,s,(s-1,1))
        print("Single repaired pair: k,r,s,z =", (k,1,s,k-1-s),
              "gap", interval(glo,ghi))
```
