```python
from math import isqrt
from fractions import Fraction
from collections import Counter, defaultdict
from typing import NamedTuple

D = 10**15

def minors(s, t, den):
    # Entry i is den**i times the leading characteristic minor at t/den.
    p = [1, t + (1-s[0])*den]
    for i in range(1, 4):
        p.append((t + (1-s[i])*den)*p[-1]
                 - den**2*s[i-1]*s[i]*p[-2])
    return p

def above(s, t, den):
    signs = [v > 0 for v in minors(s, t, den) if v]
    return sum(x != y for x, y in zip(signs, signs[1:]))

class Result(NamedTuple):
    k: int
    h: int
    a: int
    b: int
    rl: int
    ru: int
    ll: int
    lu: int
    gl: int
    gu: int

def test(k, h, a, b):
    s = (k-a, a, b, k+h-b)
    d = (k-1, k-1+b, k+h-1+a, k+h-1)
    terms = [(z*(z-1)//2, v*v) for z, v in zip(s, d)]
    terms += [(s[i]*s[i+1], d[i]*d[i+1]) for i in range(3)]
    rl = ru = 0
    for edges, rad in terms:
        num = (D*edges)**2
        f = isqrt(num//rad)  # floor(D*edges/sqrt(rad))
        rl += f
        ru += f + (f*f*rad != num)

    # The two nonadjacent interior cells give a quotient subspace
    # with minimum Rayleigh quotient >= 0; omitted modes are -1.
    ll, lu = -D, max(d)*D
    while lu-ll > 1:
        t = (ll+lu)//2
        if above(s, t, D) >= 2:
            ll = t
        else:
            lu = t
    return Result(k, h, a, b, rl, ru, ll, lu, rl-lu-D, ru-ll-D)

rows = []
for j in range(4, 15):
    k = 1 << j
    for h in (0, 1, isqrt(k)):
        for i in range(j):
            for v in range((k+h-1).bit_length()):
                rows.append(test(k, h, 1 << i, 1 << v))

hits = [r for r in rows if r.gu < 0]
print("All printed interval endpoints have denominator", D)
print("ordered tuples, strictly positive, strictly negative, unresolved:",
      len(rows), sum(r.gl > 0 for r in rows), len(hits),
      sum(r.gl <= 0 <= r.gu for r in rows))
print("k | certified interval for minimum gap | possible minimizing (h,a,b)")
for k in sorted({r.k for r in rows}):
    group = [r for r in rows if r.k == k]
    low, high = min(r.gl for r in group), min(r.gu for r in group)
    print(k, (low, high), [(r.h,r.a,r.b) for r in group if r.gl <= high])
print("minimum gap by offset type:")
for name, group in [
    ("zero", [r for r in rows if r.h == 0]),
    ("one", [r for r in rows if r.h == 1]),
    ("isqrt(k)", [r for r in rows if r.h > 1]),
]:
    r = min(group, key=lambda x:x.gu)
    print(name, (min(x.gl for x in group), r.gu), "at", r[:4])

groups = defaultdict(list)
for r in rows:
    if r.h == 0 and r.a <= r.b:
        groups[r.k,r.a*r.b].append(r)
trend = Counter()
for group in groups.values():
    group.sort(key=lambda r:r.b)  # balanced to thin, at fixed area
    for x, y in zip(group, group[1:]):
        trend["thinner lowers gap" if y.gu < x.gl else
              "thinner raises gap" if y.gl > x.gu else "unresolved"] += 1
print("equal cliques, adjacent aspect-ratio comparisons at fixed area:", dict(trend))
print("k=4096, h=0, ab=4096: (a,b), k-R interval, gap interval")
for r in sorted(groups[4096,4096], key=lambda r:r.b):
    print((r.a,r.b), (r.k*D-r.ru,r.k*D-r.rl), (r.gl,r.gu))

if hits:
    r = min(hits, key=lambda x:(2*x.k+x.h, x.gu))
    s = (r.k-r.a, r.a, r.b, r.k+r.h-r.b)
    # Choose R-1 < q < lambda_2, avoiding roots of all leading minors.
    for i in range(1, 12):
        q = Fraction(i*(r.ru-D)+r.ll, (i+1)*D)
        p = minors(s, q.numerator, q.denominator)
        if all(p):
            break
    assert all(p) and above(s, q.numerator, q.denominator) >= 2
    assert Fraction(r.ru, D) < 1+q
    print("HIT (k,h,a,b), cells, R interval, q, scaled Sturm minors:")
    print(r[:4], s, (r.rl,r.ru), q, p)
```
