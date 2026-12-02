```python
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, gcd
from fractions import Fraction
from time import monotonic
import sympy as sp

N = 48
t = sp.Symbol("t")
bits = factorial(N).bit_length() + 1
T = 1 << bits
mask = T - 1
fac = [factorial(i) for i in range(N + 1)]

# q[k] is the gamma polynomial of 1+x+...+x^k evaluated at T.
q = [1, 1]
for k in range(2, N + 1):
    q.append(q[-1] - T*q[-2])

def gaps(b):
    s = sum(b)
    L = 0
    ways = 1
    for i in range(len(b)-1, -1, -1):
        a = b[i]
        L += a
        # ways = L! times the greedy probability on this gap.
        if a != 1:
            ways *= a * (fac[L-1] // fac[L-a])
        yield i, len(b)-i, comb(s, L)*ways

@lru_cache(None)
def aug(b):
    if not b:
        return 1
    # s! times this prefix's contribution to A^{-1}, in gamma form.
    return sum((1 if k % 2 else -1)*w*q[k]*aug(b[:i])
               for i, k, w in gaps(b))

def gamma(b):
    # At the last gap, Z_k-A_k = (-1)^(k+1)(1+...+x^(k-1)).
    v = sum((1 if k % 2 else -1)*w*q[k-1]*aug(b[:i])
            for i, k, w in gaps(b))
    d = (len(b)-1)//2
    g = []
    for _ in range(d+1):
        g.append(v & mask)
        v >>= bits
    # By the minimum-label expansion, each coefficient counts orders,
    # and the different coefficients count disjoint subsets of the n! orders.
    assert v == 0 and min(g) > 0 and sum(g) <= fac[sum(b)]
    return tuple(g)

def profiles(r):
    yield (1,)*(r-1) + (5,)
    for a, last in [(2, 4), (3, 3)]:
        for i in range(r-1):
            b = [1]*(r-1) + [last]
            b[i] = a
            yield tuple(b)
    for i, j in combinations(range(r-1), 2):
        b = [1]*(r-1) + [3]
        b[i] = b[j] = 2
        yield tuple(b)

def primitive(g):
    h = gcd(*g)
    return tuple(x//h for x in g)

def evalnum(g, y):
    p, den = y.numerator, y.denominator
    h, power = g[-1], 1
    for a in reversed(g[:-1]):
        power *= den
        h = h*p + a*power
    return h

def dyadic_between(l, h):
    assert l < h
    den = 1
    while (h-l)*den < 2:
        den *= 2
    y = Fraction(round((l+h)*den/2), den)
    assert l < y < h
    return y

def isolate(g, precision):
    P = sp.Poly.from_list(list(reversed(g)), t, domain=sp.ZZ)
    intervals = P.intervals(eps=sp.Rational(1, 2**precision))
    if len(intervals) != P.degree() or any(m != 1 or a >= 0 or b > 0
                                           for ((a,b),m) in intervals):
        return None, str(intervals)
    return [(Fraction(int(a.p), int(a.q)), Fraction(int(b.p), int(b.q)))
            for ((a,b),m) in intervals], None

def certify(rows, n):
    d = len(rows[0][1])-1
    active = {}
    prec = n+6
    next_idx = 0
    while True:
        I, err = isolate(rows[next_idx][1], prec)
        if err:
            return None, ("individual isolation", rows[next_idx], err)
        active[next_idx] = I
        bounds = [(max(I[j][1] for I in active.values()),
                   min(I[j+1][0] for I in active.values())) for j in range(d-1)]
        if any(l >= h for l,h in bounds):
            for j in range(d-1):
                a = max(active, key=lambda a: active[a][j][0])
                b = min(active, key=lambda b: active[b][j+1][1])
                if active[a][j][0] > active[b][j+1][1]:
                    return None, ("incompatible", j, rows[a], active[a][j],
                                  rows[b], active[b][j+1])
            prec *= 2
            if prec > 1000:
                return None, ("unresolved touching bounds", list(active), bounds)
            for idx in active:
                active[idx], err = isolate(rows[idx][1], prec)
                assert err is None
            continue
        sep = [dyadic_between(l,h) for l,h in bounds]
        next_idx = next((idx for idx, (_,g) in enumerate(rows)
                         if any((-1)**(d-j-1)*evalnum(g, y) <= 0
                                for j,y in enumerate(sep))), None)
        if next_idx is None:
            return sep, len(active)
        assert next_idx not in active

start = monotonic()
total = 0
for n in range(9, N+1):
    r = n-4
    rows = []
    for b in profiles(r):
        g = gamma(b)
        if b[-1] == 5:
            # There are n!/5! flags in the uniform dual U_{n-4,n}.
            assert g[0] == fac[5]*comb(n-1, r-1)
        rows.append((b, primitive(g)))
    assert len(rows) == comb(r+1, 2)
    sep, info = certify(rows, n)
    if sep is None:
        print("STOP", n, info, flush=True)
        break
    total += len(rows)
    print("PASS", n, "profiles", len(rows), "degree", (r-1)//2,
          "isolated", info, "cumulative", total,
          "seconds", round(monotonic()-start, 2), flush=True)
    if n in (9, 12, 24, 36, N):
        print("separators", n, tuple(map(str, sep)), flush=True)
    if n == 9:
        print("n! times G per flag, examples",
              [(b, gamma(b)) for b,_ in (rows[0], rows[1], rows[-1])],
              flush=True)
    if monotonic()-start > 210:
        break
```
