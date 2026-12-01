```python
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, combinations, product
from math import factorial, prod

r = 7
qs = range(12, 65)

@cache
def descending(a):
    return prod(F(v, s) for v, s in zip(a, accumulate(a)))

@cache
def row(a):
    z = factorial(sum(a))
    exact = {}
    g = [0]*4
    for s in range(32):
        if s & (s << 1):
            continue
        b = [0] + [i+1 for i in range(5) if s >> i & 1] + [7]
        p = z * prod(descending(a[i:j]) for i, j in zip(b, b[1:]))
        assert p.denominator == 1
        exact[s] = int(p) - sum(v for u, v in exact.items() if u & s == u)
        assert exact[s] > 0
        g[s.bit_count()] += exact[s]
    return tuple(g)

@cache
def partitions(m, least=1):
    if not m:
        return ((),)
    return tuple((j,) + tail for j in range(least, m+1)
                 for tail in partitions(m-j, j))

@cache
def options(m, paired):
    if not paired:
        return ((m, (((m,), 1),)),)
    return tuple((p, tuple(((c, m-c), h) for c, h in Counter(p).items()))
                 for p in partitions(m) if len(p) >= 2)

def weak(total, k):
    if k == 1:
        yield (total,)
    else:
        for i in range(total+1):
            for tail in weak(total-i, k-1):
                yield (i,) + tail

def packets(n, omitted):
    # A partial flag omitting rank i leaves a rank-two interval on m elements.
    # Its parallel classes of sizes c give refinements (c,m-c), once per class.
    widths = []
    i = 2
    while i <= 7:
        widths.append(2 if i in omitted else 1)
        i += widths[-1]
    for extras in weak(n-7, len(widths)):
        opts = [options(w+e, w == 2) for w, e in zip(widths, extras)]
        for packet in product(*opts):
            g = [0]*4
            weight = 0
            for refinement in product(*(v for _, v in packet)):
                a = (1,) + sum((u for u, _ in refinement), ())
                m = prod(h for _, h in refinement)
                weight += m
                for j, v in enumerate(row(a)):
                    g[j] += m*v
            yield tuple(g), weight, (1,) + tuple(p for p, _ in packet)

def first_margin(g, q):
    a,b,c,d = g
    return ((-a*q+b)*q-c)*q+d  # -q^3 G(-1/q)

schedules = [s for k in range(4) for s in combinations(range(2,7), k)
             if all(j-i >= 2 for i,j in zip(s,s[1:]))]
success = []
for s in schedules:
    safe = set(qs)
    count = 0
    for g, w, desc in packets(15, s):
        count += 1
        safe = {q for q in safe if first_margin(g,q) > 0}
        a,b,c,d = g
        assert min(a, d, 27*a-18*b+12*c-8*d) > 0
    print("omitted ranks", s, "n=15 packet types", count,
          "all strict first-cut denominators within scan", sorted(safe), flush=True)
    if safe:
        success.append((s, count, safe))

if success:
    s, _, safe15 = min(success, key=lambda v: (len(v[0]), v[1], v[0]))
    data = [(n,g,w,h) for n in range(7,16) for g,w,h in packets(n,s)]
    safe = [q for q in sorted(safe15)
            if all(first_margin(g,q)>0 for n,g,w,h in data)]
    print("chosen omitted ranks", s, "pooled q", safe, flush=True)
    if safe:
        def margin(rec,q):
            n,g,w,h = rec
            return F(first_margin(g,q), q**3 * factorial(n)*w)
        q = max(safe, key=lambda j: min(margin(rec,j) for rec in data))
        worst = min(data, key=lambda rec: margin(rec,q))
        print("pooled certificate q", q, "packet count", len(data),
              "min signed W per flag", margin(worst,q), "attained", worst, flush=True)
        for n in range(7,16):
            vals = [(margin(rec,q),rec[3]) for rec in data if rec[0]==n]
            print(n, "packets", len(vals), "minimum and type", min(vals, key=lambda v:v[0]))
        bad = [(a,g) for a,g in row_examples] if False else [
            ((1,)+tuple(1+j for j in e), row((1,)+tuple(1+j for j in e)))
            for e in weak(8,6) if first_margin(row((1,)+tuple(1+j for j in e)),q)<=0]
        print("n=15 individual first-cut failures", len(bad),
              "example compositions", [a for a,_ in bad[:6]])
```
