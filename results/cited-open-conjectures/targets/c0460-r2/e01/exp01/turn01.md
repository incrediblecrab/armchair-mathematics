```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import isqrt
import sympy as sp

# A signature represents sum(c / sqrt(q)); q=1 includes the radius term.
def sig(c):
    return tuple(sorted((q, n) for q, n in c.items() if n))

@cache
def root_parts(q):
    a = max(k for k in range(1, isqrt(q) + 1) if q % (k*k) == 0)
    return a, q // (a*a)

@cache
def sign(t):
    scale = 1 << 64
    while True:
        midpoint = sum(n * (2*isqrt(scale*scale // q) + 1) for q, n in t)
        error = sum(abs(n) for _, n in t)
        if abs(midpoint) > error:
            return 1 if midpoint > 0 else -1
        if scale == 1 << 64:
            reduced = Counter()
            for q, n in t:
                a, b = root_parts(q)
                reduced[b] += Fraction(n, a)
            if not any(reduced.values()):
                return 0
        scale *= scale

@cache
def compare(t, u):
    c = Counter(dict(t))
    c.subtract(dict(u))
    return sign(sig(c))

@cache
def optimize_coordinate(types):
    one, two = Counter({1: -1}), Counter({1: -2})
    for a, b in types:
        one[a*b] += 1
        two[2*a] += 1
        two[2*b] += 1
    t, u = sig(one), sig(two)
    return (u, 2) if compare(u, t) < 0 else (t, 1)

def exact(t):
    return str(sum(n / sp.sqrt(q) for q, n in t))

def search(d):
    identity = tuple(range(d))
    full = (1 << d) - 1
    best, counts = {}, Counter()
    triples = 0

    def record(label, margin, detail):
        if label not in best or compare(margin, best[label][0]) < 0:
            best[label] = margin, detail

    for p in permutations(identity):
        order = identity
        edges = [set() for _ in identity]
        deg = Counter()
        s = 0
        while True:
            x = 0
            s += 1
            for i in order:
                bit = 1 << i
                y = x | bit
                for lo in (x, full ^ y):
                    if lo not in edges[i]:
                        edges[i].add(lo)
                        deg[lo] += 1
                        deg[lo | bit] += 1
                x = y
            total = Counter({1: 1})
            doubled = []
            for i, lows in enumerate(edges):
                bit = 1 << i
                types = tuple(sorted(tuple(sorted((deg[v], deg[v | bit]))) for v in lows))
                contribution, length = optimize_coordinate(types)
                total.update(dict(contribution))
                if length == 2:
                    doubled.append(i+1)
            margin = sig(total)
            k = len(doubled)
            detail = (tuple(i+1 for i in p), s, tuple(doubled))
            counts[k] += 1
            triples += 1
            record("all", margin, detail)
            if len(deg) > 2*d:
                record("noncycle", margin, detail)
            if k:
                record("strict improvement", margin, detail)
            record(("exactly k doubled", k), margin, detail)
            if sign(margin) < 0:
                print("COUNTEREXAMPLE", d, detail, "1+R-D =", exact(margin), flush=True)
                return True
            order = tuple(p[i] for i in order)
            if order == identity:
                break

    print("d =", d, "parameter triples =", triples, "counts by #strict doublings =", dict(sorted(counts.items())))
    labels = ["all", "noncycle", "strict improvement", ("exactly k doubled", max(counts))]
    for label in labels:
        if label in best:
            margin, detail = best[label]
            print(" ", label, "(pi one-line, s, doubled coordinates) =", detail, "1+R-D =", exact(margin))
    return False

for d in range(2, 8):
    if search(d):
        break
```
