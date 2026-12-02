```python
from math import comb, gcd
from fractions import Fraction
from collections import Counter

def single(k):
    def rank(a, b):
        return min(3, min(a, 2) + b)

    col = {}
    for a in range(k + 1):
        for b in range(16 - k):
            r = rank(a, b)
            if (a and rank(a-1, b) < r) or (b and rank(a, b-1) < r):
                continue
            D = a + b - r
            h = [0]*D + [(-1)**D]
            for (i, j), (e, v) in col.items():
                if i <= a and j <= b:
                    d = D - e
                    assert d > 0
                    w = (-1)**d * comb(a, i) * comb(b, j)
                    for s, z in enumerate(v):
                        for u in range(d+1):
                            h[s+u] -= w*z
            if D:
                assert h.pop() == 0 and h == h[::-1]
            col[a, b] = D, h
    D, h = col[k, 15-k]
    assert D == 12
    h = h.copy()
    g = []
    for i in range(6):
        g.append(h[i])
        for j in range(12-2*i):
            h[i+j] -= g[-1]*comb(11-2*i, j)
    assert not any(h)
    return g

g0 = single(0)
delta = [[x-y for x, y in zip(single(k), g0)] for k in (3, 4, 5)]
print("G0 and corrections, ascending:", g0, *delta, sep="\n")

def gamma(c):
    return [v + sum(a*d[i] for a, d in zip(c, delta)) for i, v in enumerate(g0)]

def primitive(p):
    while p and not p[-1]:
        p.pop()
    return [v//gcd(*p) for v in p] if p else []

def sturm(p):
    p = primitive(p.copy())
    seq = [p, primitive([i*p[i] for i in range(1, len(p))])]
    while seq[-1]:
        a, b = seq[-2].copy(), seq[-1]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            scale = abs(b[-1])
            mult = a[-1] * (1 if b[-1] > 0 else -1)
            a = [scale*v for v in a]
            for j, v in enumerate(b):
                a[shift+j] -= mult*v
            a = primitive(a)
        seq.append([-v for v in a])
    seq.pop()
    def variations(values):
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    left = variations([q[-1]*(-1)**(len(q)-1) for q in seq])
    right = variations([q[0] for q in seq])
    assert p[0] != 0
    return len(p)-1, len(p)-len(seq[-1]), left-right

hist = [(a,b,c) for c in range(3) for b in range(14-c) for a in range(14-b-c)]
assert len(hist) == 274
counts = Counter()
for c in hist:
    key = sturm(gamma(c))
    counts[key] += 1
    if key[1] != key[2]:
        print("DEFICIT:", c, gamma(c), key)
print("(degree, square-free degree, distinct negative roots):", dict(counts))

vertices = [(a,b,c) for c in (0,2) for a,b in ((0,0),(13-c,0),(0,13-c))]
ps = [gamma(c) for c in vertices]
def bounds(s):
    a, b = s.numerator, s.denominator
    vals = [sum(v*a**i*b**(5-i) for i,v in enumerate(p)) for p in ps]
    return min(vals), max(vals)

grid = sorted({-m*Fraction(2)**j for j in range(-35, 10) for m in range(1, 33)})
want = 1
cert = []
for s in grid:
    lo, hi = bounds(s)
    if (want == 1 and lo > 0) or (want == -1 and hi < 0):
        cert.append((s, lo, hi))
        want = -want
        if len(cert) == 4:
            break
print("common separators and bounds for denominator^5 G:", cert)
print("leading and constant coefficient ranges:",
      (min(p[-1] for p in ps), max(p[-1] for p in ps)),
      (min(p[0] for p in ps), max(p[0] for p in ps)))
```
