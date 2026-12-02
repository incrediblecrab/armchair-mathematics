```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, prod

@cache
def odd(d):  # (2d+1)!!, including (-1)!!
    return 1 if d <= 0 else (2*d+1)*odd(d-1)

def ins(xs, *v):
    return tuple(sorted(xs + v))

@cache
def drops(xs):
    return tuple((v, m, xs[:j] + xs[j+1:])
                 for v, m in Counter(xs).items() for j in [xs.index(v)])

@cache
def cuts(xs):
    states = [((), (), 1)]
    for v, m in Counter(xs).items():
        states = [(l+(v,)*i, r+(v,)*(m-i), c*comb(m, i))
                  for l, r, c in states for i in range(m+1)]
    return tuple((l, r, c, sum(l)-len(l)+2) for l, r, c in states)

@cache
def I(ds):
    n = len(ds)
    g, rem = divmod(sum(ds)-n+3, 3)
    if rem or g < 0 or 2*g-2+n <= 0 or not n:
        return Q(0)
    if g == 0:
        return Q(factorial(n-3), prod(factorial(v) for v in ds))
    if n == 1:
        return Q(1, 24**g * factorial(g))
    d, rest = ds[0], ds[1:]
    if d == 0:
        return sum((m*I(ins(t, v-1)) for v, m, t in drops(rest) if v), Q(0))
    if d == 1:
        return (2*g-2+len(rest))*I(rest)

    join = sum((m*(odd(d+v-1)//odd(v-1))*I(ins(t, d+v-1))
                for v, m, t in drops(rest)), Q(0))
    boundary = Q(0)
    for a in range((d-2)//2+1):
        b = d-2-a
        term = I(ins(rest, a, b))
        for l, r, c, shift in cuts(rest):
            h, rem = divmod(a+shift, 3)
            if rem or not 0 <= h <= g:
                continue
            if 2*h-1+len(l) <= 0 or 2*(g-h)-1+len(r) <= 0:
                continue
            term += c*I(ins(l, a))*I(ins(r, b))
        boundary += (1 if a == b else 2)*odd(a)*odd(b)*term
    return (2*join+boundary)/(2*odd(d))

def vp_int(z):
    assert z != 0
    e = 0
    while z % 7 == 0:
        e += 1
        z //= 7
    return e

def val(q):
    return vp_int(q.numerator)-vp_int(q.denominator)

def residue(q):
    q = 7**8*q
    return q.numerator*pow(q.denominator, -1, 49) % 49

def profiles(s, n, lo=0):
    if n == 1:
        if s >= lo:
            yield (s,)
        return
    for v in range(lo, s//n+1):
        for t in profiles(s-v, n-1, v):
            yield (v,)+t

@cache
def reduction(ds):
    if ds[0] >= 2:
        return {ds: 1}
    d, rest = ds[0], ds[1:]
    branches = ([(rest, 40+len(rest))] if d == 1 else
                [(ins(t, v-1), m) for v, m, t in drops(rest) if v])
    out = Counter()
    for child, m in branches:
        for t, c in reduction(child).items():
            out[t] += m*c
    return out

assert I((2,3)) == Q(29,5760)
fixed = (3,)*7+(47,)
f = I(fixed)
print("fixed profile, reduced I, valuation, 7^8 I mod 49:",
      fixed, f, val(f), residue(f), flush=True)

P = list(profiles(21, 7))
A = [u for u in P if u[0] >= 2]
assert len(A) == 15
print("admissible first seven exponents, valuation, scaled residue:")
for u in A:
    q = I(u+(47,))
    print(u, val(q), residue(q))
    
hist = Counter()
leafset = set()
total = Q(0)
weight = 0
hits = []
for u in A + [v for v in P if v[0] < 2]:
    ds = u+(47,)
    q = I(ds)
    e = val(q)
    hist[e] += 1
    m = factorial(7)//prod(factorial(k) for k in Counter(u).values())
    total += m*q
    weight += m
    expansion = reduction(ds)
    leafset.update(expansion)
    assert sum((c*I(t) for t,c in expansion.items()), Q(0)) == q
    if e == -8:
        t, c = next((t,c) for t,c in expansion.items() if val(c*I(t)) == -8)
        hits.append((ds, q, t, c, I(t)))

assert weight == comb(27,6)
print("all profile count and valuation histogram:", len(P), sorted(hist.items()))
print("ordered coefficient: valuation, scaled residue, nonfixed orbit sum mod 7:",
      val(total), residue(total), residue((total-f)/7) % 7)
lh = Counter(val(I(t)) for t in leafset)
print("distinct admissible reduction leaves and valuation histogram:",
      len(leafset), sorted(lh.items()))
print("number of direct profile hits:", len(hits))
if hits:
    print("first hit (profile, I, admissible leaf, integer coefficient, leaf I):",
          hits[0])
best = min(leafset, key=lambda t: (val(I(t)), len(t), t))
print("strongest admissible leaf (profile, reduced I, valuation):",
      best, I(best), val(I(best)))
```
