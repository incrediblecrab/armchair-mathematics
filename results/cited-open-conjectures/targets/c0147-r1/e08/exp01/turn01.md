```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import prod
import sympy as sp

# Polynomials are tuples of integer coefficients in ascending degree.
def trim(a):
    end = len(a)
    while end and not a[end-1]:
        end -= 1
    return tuple(a[:end])

def lin(a, b, k=1):
    v = list(a) + [0]*max(0, len(b)-len(a))
    for j, x in enumerate(b):
        v[j] += k*x
    return trim(v)

def mul(a, b):
    if not a or not b:
        return ()
    v = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                v[i+j] += x*y
    return trim(v)

def exact_div(a, b):
    assert b
    v = list(a)
    z = [0]*max(0, len(a)-len(b)+1)
    for i in reversed(range(len(z))):
        z[i], rem = divmod(v[i+len(b)-1], b[-1])
        assert rem == 0, "nonintegral quotient"
        if z[i]:
            for j, x in enumerate(b):
                v[i+j] -= z[i]*x
    assert not any(v), "nonzero polynomial remainder"
    return trim(z)

def partitions(n, cap, slots):
    if n == 0:
        yield ()
    elif slots and cap*slots >= n:
        for i in range(min(n, cap), (n+slots-1)//slots-1, -1):
            for tail in partitions(n-i, i, slots-1):
                yield (i,)+tail

# For X=(y1,q*y1,...,yr,q*yr), the Schur alternant denominator is
# q^binom(r,2)*(1-q)^r*M^(2*r-1)*Delta. Extract from its numerator
# in pairs of rows. The common q^binom(r,2)*(1-q)^r cancels in the ratio.
def extractor(r, m, lam):
    b = tuple((lam[i] if i < len(lam) else 0)+2*r-1-i for i in range(2*r))
    @cache
    def det(rem, sums):
        if not sums:
            return (1,)
        out = ()
        for i, u in enumerate(rem):
            for j in range(i+1, len(rem)):
                v = rem[j]
                if u+v != sums[0]:
                    continue
                rest = rem[:i]+rem[i+1:j]+rem[j+1:]
                t = det(rest, sums[1:])
                if t:
                    sign = (-1)**(i+j-1)
                    out = lin(out, (0,)*v+t, sign)
                    out = lin(out, (0,)*u+t, -sign)
        return out
    def ct(shift):
        return det(b, tuple(sorted(m+2*r-1-x for x in shift)))
    return ct

def hooks(mu):
    H, Hp = (1,), (1,)
    for i, w in enumerate(mu):
        for j in range(1, w+1):
            a = w-j
            l = sum(t >= j for t in mu[i+1:])
            H = mul(H, (1,)*(a+2*l+2))
            Hp = mul(Hp, (1,)*(a+2*l+1))
    return H, Hp

q = sp.Symbol("q")
def expr(a):
    return sum(x*q**i for i, x in enumerate(a) if x)

for r in (4, 5):
    zero = (0,)*r
    roots = [tuple(int(h == i)-int(h == j) for h in range(r))
             for i in range(r) for j in range(r) if i != j]
    pairs = Counter(tuple(sorted(x+y for x, y in zip(u, v)))
                    for u in roots for v in roots)
    unit = extractor(r, 0, ())
    A0 = unit(zero)
    B0 = tuple(len(roots)*x for x in unit(roots[0]))
    C0 = ()
    for shift, count in pairs.items():
        C0 = lin(C0, unit(shift), count)
    den = lin(mul(C0, A0), mul(B0, B0), -1)
    assert den
    print("r", r, "c =", sp.factor(expr(B0)/expr(A0)), flush=True)
    for m in range(2, 7):
        mu = (m+1,)+(m,)*(r-2)+(m-1,)
        prefix = tuple(accumulate(mu+(0,)*r))
        H, Hp = hooks(mu)
        D = len(H)-1
        stats = Counter()
        latest = None
        first_negative = None
        for lam in partitions(r*m, m+1, 2*r):
            if any(x > y for x, y in zip(accumulate(lam), prefix)):
                continue
            stats["targets"] += 1
            ct = extractor(r, m, lam)
            A = ct(zero)
            B = tuple(len(roots)*x for x in ct(roots[0]))
            num = lin(mul(B, A0), mul(A, B0), -1)
            p = exact_div(mul(Hp, num), den)
            if lam == mu:
                assert p == H
                stats["diagonal"] += 1
            assert len(p) <= D+1
            vals = p+(0,)*(D+1-len(p))
            assert vals == vals[::-1]
            stats["negative"] += sum(x < 0 for x in vals)
            stats["positive"] += sum(x > 0 for x in vals)
            stats["zero_entries"] += vals.count(0)
            if not p:
                stats["zero_polynomials"] += 1
                continue
            L = next(i for i, x in enumerate(p) if x)
            stats["interior_zeros"] += p[L:].count(0)
            if latest is None or L > latest[0]:
                latest = (L, lam, p[L], D//2, vals[D//2])
            if first_negative is None and min(vals) < 0:
                d = next(i for i, x in enumerate(vals) if x < 0)
                first_negative = (mu, lam, 2, d, vals[d])
        assert stats["diagonal"] == 1
        print("r,m,D", (r,m,D), dict(stats), "latest", latest,
              "negative_candidate", first_negative, flush=True)
```
