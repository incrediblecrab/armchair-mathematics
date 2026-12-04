```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from collections import Counter
import sympy as sp

B = 72
D = 1 << B
S = 2 * B
z = sp.symbols("z")
Z = sp.Poly(z, z, domain=sp.ZZ)
types = [(t, k) for t in range(1, 9) for k in range(3, 8)]
poly = {}
for k in range(3, 8):
    a, b = Z, Z*Z - k
    for t in range(1, 9):
        poly[t, k] = (a, b)
        a, b = b, Z*b - a

@lru_cache(maxsize=32768)
def arm(A, x):
    # At z=x/D, return D^t times the numerator and D^(t+1)
    # times the denominator of the attachment resolvent.
    t, k = A
    a, b = x, x*x - (k << S)
    for _ in range(t-1):
        a, b = b, x*b - (a << S)
    return a, b

def isolate(f, lo, hi):
    u, v = f(lo), f(hi)
    assert u <= 0 <= v, (lo, hi, u, v)
    if u == 0:
        return lo, lo
    if v == 0:
        return hi, hi
    while hi-lo > 1:
        x = (lo+hi)//2
        y = f(x)
        if y < 0:
            lo = x
        elif y > 0:
            hi = x
        else:
            return x, x
    return lo, hi

# Removing the hub leaves a path and isolated vertices, all below 2.
# Thus the sign at 2 detects exactly the arms with radius above 2.
poles = {}
for A in types:
    if arm(A, 2*D)[1] < 0:
        poles[A] = isolate(lambda x: arm(A, x)[1], 2*D, 4*D)

equal_pairs = []
for A, C in combinations(poles, 2):
    a, b = poles[A]
    c, d = poles[C]
    if b < c or d < a:
        continue
    h = sp.gcd(poly[A][1], poly[C][1])
    u, v = max(a, c), min(b, d)
    assert h.eval(sp.Rational(u, D))*h.eval(sp.Rational(v, D)) <= 0
    assert (a, b) == (c, d)
    equal_pairs.append((A, C))

def y_roots(arms):
    A, C, E = arms  # descending certified pole order
    def numerator(x):
        a, b = arm(A, x)
        c, d = arm(C, x)
        e, f = arm(E, x)
        bd = b*d
        return (x*bd - ((a*d+c*b) << S))*f - ((e*bd) << S)
    p, q = poles[A], poles[C]
    # The denominator product has signs + and - on the two intervals.
    first = isolate(numerator, p[1], 9*D)
    second = isolate(lambda x: -numerator(x), q[1], p[0])
    return first, second

def comet_roots(n, k):
    ell = n-2*k
    # Merge each nonempty leaf class into its normalized indicator.
    # The omitted eigenvalues are zero; the weighted path has two
    # positive eigenvalues since it has at least four vertices.
    weights = ([k] + [1]*(ell-1) + [k]) if k else [1]*(n-1)
    weights = [w << S for w in weights]
    def above(x):
        a, b = 1, x
        last, changes = 1, 0
        for w in weights:
            a, b = b, x*b-w*a
            if b:
                sign = 1 if b > 0 else -1
                changes += sign != last
                last = sign
        return changes  # variations of leading minors at positive x
    def kth(j):
        lo, hi = 0, (k+3)*D
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= j:
                lo = mid
            else:
                hi = mid
        return lo, hi
    return kth(1), kth(2)

def gap(roots):
    (a,b), (c,d) = roots
    return a-d, b-c

@lru_cache(None)
def comet_min(n):
    rows = []
    for k in range((n-2)//2+1):
        roots = comet_roots(n, k)
        rows.append((gap(roots), k, roots))
    best = min(rows, key=lambda row: row[0][1])
    assert all(best[0][1] < g[0] for g,k,_ in rows if k != best[1])
    assert best[0][0] > 0
    return best

stats = Counter()
rows = []
for trip in combinations(types, 3):
    if any(A not in poles for A in trip):
        stats["radius<=2"] += 1
        continue
    if len({poles[A] for A in trip}) != 3:
        stats["equal radius"] += 1
        continue
    n = 1+sum(t+k for t,k in trip)
    if n < 21:
        stats["order<21"] += 1
        continue
    arms = tuple(sorted(trip, key=poles.get, reverse=True))
    roots = y_roots(arms)
    gy = gap(roots)
    gc, k, cr = comet_min(n)
    assert gy[0] > 0
    rl, ru = Fraction(gy[0], gc[1]), Fraction(gy[1], gc[0])
    rows.append((rl, ru, n, arms, gy, k, gc, roots, cr))
    stats["tested"] += 1

assert sum(stats.values()) == 9880
rows.sort()
orders = sorted({r[2] for r in rows})
print("D =", D, "eligible arms =", len(poles), "equal pole pairs =", equal_pairs)
print("filter counts =", dict(stats), "orders =", orders)
print("comet parameters evaluated =", sum((n-2)//2+1 for n in orders))
print("ratios certified > 1, > 9/4, or < 1:",
      sum(r[0]>1 for r in rows), sum(r[0]>Fraction(9,4) for r in rows),
      sum(r[1]<1 for r in rows))
print("unique closest certified:", rows[0][1] < min(r[0] for r in rows[1:]))
print("closest five: n, arms (t,k), D*gY interval, comet k, D*gC interval, "
      "outward bounds on 10^6*ratio")
for rl,ru,n,arms,gy,k,gc,roots,cr in rows[:5]:
    print(n, arms, gy, k, gc, (int(10**6*rl), -((-10**6*ru)//1)))
r = rows[0]
print("closest D*pole intervals:", [poles[A] for A in r[3]])
print("closest D*(lambda1,lambda2) intervals: Y =", r[7], "comet =", r[8])
print("per order: n, count, floor(lower bound on 1000*minimum ratio)")
for n in orders:
    rs = [r for r in rows if r[2] == n]
    print(n, len(rs), int(1000*min(r[0] for r in rs)))
```
