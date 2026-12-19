```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from math import factorial, prod

def v5(x):
    assert x != 0
    e = 0
    while x % 5 == 0:
        x //= 5
        e += 1
    return e

@cache
def df(d):
    return prod(range(1, 2*d + 2, 2))  # (2d+1)!!, including d=-1

def asc(xs):
    return tuple(sorted(xs))

@cache
def dvv(ds):
    n = len(ds)
    z = sum(ds) - n + 3
    if not n or z < 0 or z % 3:
        return F(0)
    g = z // 3
    if g == 0:
        return F(factorial(n-3), prod(map(factorial, ds)))
    if n == 1:
        return F(1, 24**g * factorial(g))
    d, rest = ds[0], ds[1:]
    children = [(e, rest[:i] + rest[i+1:]) for i, e in enumerate(rest)]
    if d == 0:
        return sum(dvv(asc((e-1,) + t)) for e, t in children if e)
    if d == 1:
        return (2*g - 2 + len(rest)) * dvv(rest)
    twice = 2 * sum((df(d+e-1)//df(e-1)) * dvv(asc((d+e-1,) + t))
                    for e, t in children)
    cuts = [(tuple(e for i, e in enumerate(rest) if m >> i & 1),
             tuple(e for i, e in enumerate(rest) if not (m >> i & 1)))
            for m in range(1 << len(rest))]
    for a in range(d-1):
        b = d-2-a
        s = dvv(asc((a,b) + rest))
        for left, right in cuts:
            x = dvv(asc((a,) + left))
            if x:
                s += x * dvv(asc((b,) + right))
        twice += df(a)*df(b)*s
    return F(twice, 2*df(d))

start = (2,3,7,12,17)
I0 = dvv(start)
norm = prod(map(df, start))
J0 = I0 * norm
print("start I =", I0, "v5(I) =", v5(I0.numerator)-v5(I0.denominator))
print("v5(double-factorial product) =", v5(norm), "v5(J) =",
      v5(J0.numerator)-v5(J0.denominator), "J mod 5^7 =",
      J0.numerator * pow(J0.denominator, -1, 5**7) % 5**7, flush=True)

delta = (4,3,2,1,0)
pairs = [(i,j) for i in range(5) for j in range(i+1,5)]
def sign(z):
    return (-1)**sum(z[i] < z[j] for i,j in pairs)

perms = [(p,sign(p)) for p in permutations(delta) if p != delta]

def shapes(t, n=5, hi=None):
    if hi is None:
        hi = t
    if n == 1:
        if t <= hi:
            yield (t,)
        return
    for a in range(min(t,hi), (t+n-1)//n-1, -1):
        for rest in shapes(t-a,n-1,a):
            yield (a,) + rest

def alt_tail(mu):
    L = tuple(x+y for x,y in zip(mu,delta))
    for p,s in perms:
        w = tuple(x-y for x,y in zip(L,p))
        if min(w) >= 0:
            yield tuple(sorted(w,reverse=True)), s

def content(mu):
    return prod(2*j-2*i+3 for i,d in enumerate(mu,1) for j in range(1,d+1))

def compositions(t,n):
    if n == 1:
        yield (t,)
    else:
        for i in range(t+1):
            for tail in compositions(t-i,n-1):
                yield (i,) + tail

@cache
def shifts(k):
    return [(tuple(3*x for x in d), factorial(k)//prod(map(factorial,d)))
            for d in compositions(k,5)]

# C[r][nu] stores 2880 * 12^r * D_{r,5}(nu).
# Expand the 5-by-5 determinant (3-27) by assigning each row a
# shift 3*d_i. Sorting the five shifted indices gives its column permutation.
C = []
def determinant_sum(g):
    out = defaultdict(int)
    for r, row in enumerate(C):
        k = g-r
        for nu,c in row.items():
            L = tuple(x+y for x,y in zip(nu,delta))
            mult = c * (factorial(g)//factorial(k))
            for shift,w in shifts(k):
                z = tuple(x+y for x,y in zip(L,shift))
                if len(set(z)) != 5:
                    continue
                mu = tuple(x-y for x,y in zip(sorted(z,reverse=True),delta))
                out[mu] += sign(z)*mult*w
    return out

# Reconstruct the finite P5 input from exact low-genus DVV rather than
# relying on OCR of Table 1. At g=r the new determinant is the identity.
for r in range(7):
    parts = list(shapes(3*r+2))
    J = {a: dvv(a[::-1])*prod(map(df,a)) for a in parts}
    lower = determinant_sum(r)
    row = {}
    for mu in parts:
        b = J[mu] + sum(s*J[w] for w,s in alt_tail(mu))
        c = (F(2880*factorial(r)*24**r, content(mu))*b - lower[mu])/factorial(r)
        assert c.denominator == 1
        if c:
            row[mu] = int(c)
    C.append(row)
print("P5 nonzero Schur terms by r =", [len(row) for row in C], flush=True)

for g in (13,14):
    raw = determinant_sum(g)
    scale = 2880*factorial(g)*24**g
    mon = {}
    hist = Counter()
    witnesses = {}
    for a in shapes(3*g+2):
        # Coefficient of x^(a+delta) in Delta*J; all nonidentity terms
        # involve lexicographically larger shapes already recovered.
        mon[a] = content(a)*raw[a] - sum(s*mon[w] for w,s in alt_tail(a))
        if a[-1] < 2:
            continue
        I = F(mon[a], scale*prod(map(df,a)))
        assert I > 0
        if g == 13 and a == start[::-1]:
            assert I == I0
        e = v5(I.denominator)
        hist[e] += 1
        witnesses.setdefault(e, (a[::-1], I))
    top = max(hist)
    a,I = witnesses[top]
    assert dvv(a) == I
    print("g =", g, "admissible unordered tuples =", sum(hist.values()),
          "denominator-exponent histogram =", dict(sorted(hist.items())))
    print("maximum =", top, "witness =", a, "reduced integral =", I,
          "excess count =", sum(v for e,v in hist.items() if e > g//2), flush=True)
```
