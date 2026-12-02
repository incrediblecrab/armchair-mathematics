```python
from functools import cache
from fractions import Fraction
from math import comb
from collections import Counter
import sympy as sp

N = 9
stride = N + 1
X = sp.Symbol("x")

def diagram(lam):
    return sum(((1 << a) - 1) << (i * stride + i) for i, a in enumerate(lam))

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

def subsets(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m

def connected(p):
    u = p & -p
    while True:
        v = u | (p & ((u << 1) | (u >> 1) | (u << stride) | (u >> stride)))
        if v == u:
            return u == p
        u = v

def boundaries(p):
    row = ((p & -p).bit_length() - 1) // stride
    top = p & (((1 << N) - 1) << (row * stride))
    e = 1 << (top.bit_length() - 1)
    return (p & ~e & ~((p << 1) | (p << stride)),
            p & ~e & ~((p >> 1) | (p >> stride)))

def trim(v):
    while v and v[-1] == 0:
        v.pop()
    return tuple(v)

def addto(v, q, sign, offset=0):
    if len(v) < len(q) + offset:
        v.extend([0] * (len(q) + offset - len(v)))
    for i, c in enumerate(q, offset):
        v[i] += sign * c

@cache
def K(p):
    if p.bit_count() == 1:
        return (1,)
    if not connected(p):
        return ()
    lo, hi = boundaries(p)
    out = []
    for side, m in enumerate((lo, hi)):
        for s in subsets(m):
            if s:
                sign = 1 if s.bit_count() % 2 else -1
                q = K(p ^ s)
                if side == 0:
                    addto(out, q, sign, 1)
                else:
                    addto(out, q, sign)
                    addto(out, q, -sign, 1)
    return trim(out)

@cache
def bern(q):
    d = len(q) - 1
    return tuple(sum(q[i] * comb(d-i, j-i) for i in range(j+1))
                 for j in range(d+1))

@cache
def increment(p, t, a):
    out = []
    for s in subsets(t):
        addto(out, K(p ^ s ^ a), (-1) ** (s.bit_count() % 2))
    return trim(out)

def evaluate(q, x):
    v = 0
    for c in reversed(q):
        v = v*x + c
    return v

root_stats = Counter()

@cache
def witness(q):
    if all(c >= 0 for c in bern(q)):
        return None
    f = sp.Poly.from_list(list(reversed(q)), X, domain=sp.ZZ)
    for endpoint, fac in [(0, X), (1, 1-X)]:
        g = sp.Poly(fac, X, domain=sp.ZZ)
        while f.eval(endpoint) == 0:
            f = f.exquo(g)
    roots = f.intervals(inf=0, sup=1)
    # Endpoint factors removed above are positive in (0,1).
    if f.eval(0) > 0 and not any(mult % 2 for _, mult in roots):
        root_stats["nonnegative after isolation"] += 1
        return None
    root_stats["negative after isolation"] += 1
    cuts = {Fraction(0), Fraction(1)}
    for (a, b), _ in roots:
        cuts.update((Fraction(int(a.p), int(a.q)), Fraction(int(b.p), int(b.q))))
    cuts = sorted(cuts)
    for x in cuts + [(a+b)/2 for a, b in zip(cuts, cuts[1:])]:
        if evaluate(q, x) < 0:
            return x
    # Isolation has already proved there is an open negative interval.
    den = 2
    while True:
        for i in range(1, den, 2):
            x = Fraction(i, den)
            if evaluate(q, x) < 0:
                return x
        den *= 2

def geometric(p, order):
    t = 0
    for a in order:
        if witness(increment(p, t, a)) is not None:
            return False
        t |= a
    return True

def subset_dp(p, m):
    paths = {0: ()}
    blocked = []
    for t in sorted(subsets(m)):
        if t not in paths:
            continue
        for a in bits(m ^ t):
            q = increment(p, t, a)
            w = witness(q)
            if w is None:
                paths.setdefault(t | a, paths[t] + (a,))
            else:
                blocked.append((t, a, q, w))
    return paths, blocked

def coord(b):
    i, j = divmod(b.bit_length()-1, stride)
    return i+1, j+1

def coordinates(m):
    return tuple(map(coord, bits(m)))

ref = diagram((9,8,7,6,5,3,1)) ^ diagram((5,3,1))
assert bern(K(ref)) == (0,)*5 + (1,9,36,192,16,2) + (0,)*6

parts = [tuple(j for j in range(N, 0, -1) if m & (1 << (j-1)))
         for m in range(1 << N)]
ds = {lam: diagram(lam) for lam in parts}
best = {}

def record(kind, lam, mu, side, p):
    key = (p.bit_count(), lam[0], lam, mu, side)
    if kind not in best or key < best[kind]:
        best[kind] = key

for n in range(1, N+1):
    stats = Counter()
    for lam in parts:
        if not lam or lam[0] != n:
            continue
        for mu in parts:
            if ds[mu] & ~ds[lam] or any(a == b for a,b in zip(lam, mu)):
                continue
            p = ds[lam] ^ ds[mu]
            if not connected(p):
                continue
            stats["cores"] += 1
            for side, m in enumerate(boundaries(p)):
                order = tuple(bits(m))
                if len(order) < 2:
                    stats["trivial boundaries"] += 1
                    continue
                f = geometric(p, order)
                r = geometric(p, order[::-1])
                stats[("min" if side == 0 else "max", f, r)] += 1
                if not f:
                    record("top-down fails", lam, mu, side, p)
                if not r:
                    record("bottom-up fails", lam, mu, side, p)
                if not (f or r):
                    paths, blocked = subset_dp(p, m)
                    kind = "DP rescue" if m in paths else "obstruction"
                    stats[kind] += 1
                    record(kind, lam, mu, side, p)
    print("width", n, dict(stats), flush=True)

print("distinct polynomials needing root isolation:", dict(root_stats))
for kind, (size, width, lam, mu, side) in best.items():
    p = ds[lam] ^ ds[mu]
    m = boundaries(p)[side]
    paths, blocked = subset_dp(p, m)
    print(kind, "cells", size, "lambda", lam, "mu", mu,
          "boundary", ("min", "max")[side], "corners", coordinates(m))
    print("valid order:", tuple(map(coord, paths[m])) if m in paths else None)
    for t, a, q, w in blocked:
        print("  blocked T =", coordinates(t), "a =", coord(a),
              "monomial coefficients low to high =", q, "Bernstein =", bern(q),
              "x =", str(w), "increment =", str(evaluate(q, w)))
```
