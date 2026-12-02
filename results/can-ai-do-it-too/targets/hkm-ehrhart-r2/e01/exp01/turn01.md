```python
from math import comb, factorial, gcd
from fractions import Fraction
from functools import cache

pairs = [(a, a+k) for a in range(4, 37) for k in (1, 3, 5)]
S = max((a+b-1)//2 for a, b in pairs) + 1  # one held-out dilation
B = [[[int(h == 0) for h in range(s+1)] for s in range(S+1)]]
for j in range(1, 42):
    prev = B[-1]
    B.append([
        [sum(prev[s-abs(q)][abs(h-q)] for q in range(-s, s+1)
             if abs(h-q) <= s-abs(q)) for h in range(s+1)]
        for s in range(S+1)
    ])

def H(a, b, s):
    u, v = B[a][s], B[b][s]
    return u[0]*v[0] + 2*sum(u[h]*v[h] for h in range(1, s+1))

@cache
def lagrange(n):
    z = [(2*j+1)**2 for j in range(n+1)]
    f = [1]  # ascending coefficients of product (X-z_j)
    for t in z:
        f = [u-t*v for u, v in zip([0]+f, f+[0])]
    basis = []
    for j, t in enumerate(z):
        q = [0]*n + [1]
        for k in reversed(range(n)):
            q[k] = f[k+1] + t*q[k+1]
        assert f[0] + t*q[0] == 0
        w = (-1)**(n-j) * (2*j+1) * comb(2*n+1, n-j)
        basis.append([w*c for c in q])
    return 4**n * factorial(2*n+1), basis

def ev(p, x):
    r = 0
    for c in reversed(p):
        r = r*x+c
    return r

def primitive(p):
    while p and not p[-1]:
        p.pop()
    return [c//g for g in [gcd(*p)] for c in p] if p else []

def neg_rem(a, b):
    # Every pseudo-division multiplier is positive, preserving Sturm signs.
    while len(a) >= len(b):
        g = gcd(a[-1], b[-1])
        u = abs(b[-1])//g
        v = (a[-1]//g) * (1 if b[-1] > 0 else -1)
        shift = len(a)-len(b)
        a = primitive([u*c - (v*b[i-shift] if i >= shift else 0)
                       for i, c in enumerate(a)])
    return [-c for c in a]

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    zero_mult = 0
    while p[0] == 0:
        zero_mult += 1
        p = p[1:]
    counts = []
    while len(p) > 1:
        chain = [p, primitive([i*p[i] for i in range(1, len(p))])]
        while True:
            r = neg_rem(chain[-2], chain[-1])
            if not r:
                break
            chain.append(r)
        left = variations(f[-1]*(-1)**(len(f)-1) for f in chain)
        right = variations(f[0] for f in chain)
        counts.append((left, right))
        p = chain[-1]  # gcd: count repeated negative roots again
    return zero_mult + sum(l-r for l, r in counts), counts, zero_mult

mid, polys, samples = {}, {}, {}
for a, b in pairs:
    n = (a+b-1)//2
    hs = [H(a, b, s) for s in range(n+2)]
    den, basis = lagrange(n)
    p = [sum(v*c for v, c in zip(hs, col)) for col in zip(*basis)]
    assert hs[:2] == [1, 1+2*a*b] and p[-1] > 0
    assert all(ev(p, (2*s+1)**2) == den*y for s, y in enumerate(hs))
    mid[a,b] = Fraction(p[0], den)
    polys[a,b], samples[a,b] = primitive(p), hs[:n+1]

for k in (1, 3, 5):
    seq = [mid[a,a+k] for a in range(4, 37)]
    print("offset", k, "negative/zero/positive",
          [sum((v > 0)-(v < 0) == s for v in seq) for s in (-1, 0, 1)],
          "first/last", str(seq[0]), str(seq[-1]),
          "strictly decreasing", all(x > y for x, y in zip(seq, seq[1:])),
          flush=True)

bad = sorted((ab for ab in pairs if mid[ab] < 0), key=lambda ab: (sum(ab), ab))
if bad:
    ab = bad[0]
    print("Midpoint counterexample:", ab, "Q(0) =", mid[ab], "H samples:", samples[ab])
else:
    failures, repeated = [], []
    for k in (1, 3, 5):
        total = expected = 0
        for a in range(4, 37):
            ab = (a, a+k)
            n = len(polys[ab])-1
            r, endpoints, z = sturm(polys[ab])
            total += r
            expected += n
            if len(endpoints) > 1 or z > 1:
                repeated.append(ab)
            if r != n:
                failures.append((ab, n, r, endpoints, z))
        print("offset", k, "nonpositive roots with multiplicity / sum of degrees:",
              total, expected, flush=True)
    print("Sturm failures:", failures, "repeated roots of Q:", repeated)
    if failures:
        ab = min((f[0] for f in failures), key=lambda ab: (sum(ab), ab))
        print("Rebuild:", ab, "Q(0) =", mid[ab], "H samples:", samples[ab])
```
