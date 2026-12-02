```python
from functools import cache
from fractions import Fraction
from math import comb
from sympy import QQ
from sympy.polys.rings import ring

# Extend the same test to all odd prime powers q >= 5, using Q[q] throughout.
R, q = ring("q", QQ)
one, zero, half = R.one, R.zero, QQ(1, 2)

@cache
def bracket(k):
    return sum((q**i for i in range(k)), zero)

@cache
def gaussian(d, k):
    if k < 0 or k > d:
        return zero
    if k == 0:
        return one
    return gaussian(d-1, k-1) + q**k * gaussian(d-1, k)

def shifted(p, origin=5):
    out = [QQ.zero] * (int(p.degree()) + 1) if p else []
    for (i,), a in p.items():
        for j in range(i+1):
            out[j] += a * comb(i, j) * origin**(i-j)
    return out

def value(p, n):
    return sum(a*n**i for (i,), a in p.items())

def limit_ratio(p, h):
    assert p.degree() <= h.degree()
    if p.degree() < h.degree():
        return Fraction(0)
    return Fraction(str(p.LC / h.LC))

def run(eps):
    # eps is the quadratic character of -1. A type is (dimension, form rank,
    # determinant character of the nonsingular quotient), with empty determinant +1.
    @cache
    def children(T):
        d, m, e = T
        if not d:
            return {}
        out = {}
        def add(mm, ee, count):
            if count:
                assert 0 <= mm < d and (mm > 0 or ee == 1)
                out[d-1, mm, ee] = count
        add(m, e, q**m * bracket(d-m))  # covector nonzero on the radical
        if not m:
            return out
        sign = e * eps**(m//2)
        if m % 2:
            iso = bracket(m-1)
            for s in (-1, 1):
                add(m-1, e*s, half*(q**(m-1) + s*sign*q**(m//2)))
        else:
            correction = sign*q**(m//2-1)
            iso = bracket(m-1) + correction
            for s in (-1, 1):
                add(m-1, e*s, half*(q**(m-1) - correction))
        add(m-2, e*eps, iso)
        assert sum(out.values(), zero) == bracket(d)
        return out

    @cache
    def below(T):
        d = T[0]
        counts = {}
        for V, n in children(T).items():
            for U, a in below(V).items():
                counts[U] = counts.get(U, zero) + n*a
        # A codimension-c subspace lies in [c]_q first hyperplanes.
        # Iterating these divisions removes exactly [c]_q! flags.
        for U in counts:
            counts[U] = counts[U].exquo(bracket(d-U[0]))
        counts[T] = one
        for k in range(d+1):
            assert sum((a for U, a in counts.items() if U[0] == k), zero) == gaussian(d, k)
        return counts

    def spans(T, mode):
        d, m, e = T
        if d == 0:
            return True
        if m == 0:
            return mode != "square"
        if m == 1:
            return mode != "zero" and e == 1
        if mode == "zero":
            return m >= 3 or e == eps
        # Every nondegenerate binary plane has (q +/- 1)/2 square-valued
        # projective points, at least two for q>=5. Such planes span the quotient;
        # lifts of any one square-valued vector span the radical by differences.
        return True

    @cache
    def flags(T, mask, mode):
        if not mask:
            return one
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum((n*flags(U, rest, mode) for U, n in below(T).items()
                    if U[0] == k and spans(U, mode)), zero)

    def gamma(T, mode):
        r = T[0]
        full = (1 << (r-1))-1
        b = [flags(T, s, mode) for s in range(full+1)]
        for i in range(r-1):
            bit = 1 << i
            for s in range(full+1):
                if s & bit:
                    b[s] = b[s] - b[s ^ bit]
        return tuple(sum((b[full ^ s] for s in range(1 << (r-2))
                          if not s & (s << 1) and s.bit_count() == k), zero)
                     for k in range((r-1)//2+1))

    for r in (5, 6, 7):
        for e in (+1, -1):
            for mode in ("zero", "square", "zero+square"):
                g = gamma((r, r, e), mode)
                if (eps, r, e, mode) == (-1, 6, 1, "zero"):
                    assert tuple(value(p, 3) for p in g) == (1535274, 7751223, 4602168)
                if (eps, r, e, mode) == (1, 6, 1, "zero+square"):
                    assert tuple(value(p, 5) for p in g) == (15380859375, 21884767500, 5140492200)
                if (eps, r, e, mode) == (1, 7, -1, "square"):
                    assert tuple(value(p, 5) for p in g) == (
                        130674193925750, 284657706409780, 132063486441660, 6891882641280)
                A, B, C = g[:3]
                if r < 7:
                    num, den = 4*A*C, B**2
                    disc = den-num
                    benchmark = den-5*A*C if r == 6 else den-8*A*C
                else:
                    D = g[3]
                    den = B**2*C**2
                    disc = den-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D
                    num = disc
                    benchmark = disc
                lim = limit_ratio(num, den)
                # Is the asymptotic ratio already a one-sided bound on this branch?
                margin = lim.numerator*den - lim.denominator*num
                if r == 7:
                    margin = -margin
                ds, bs, ms = shifted(disc), shifted(benchmark), shifted(margin)
                print((eps, r, e, mode), "degrees", tuple(int(p.degree()) for p in g),
                      "disc positive shifted coefficients", sum(a > 0 for a in ds), "/", len(ds),
                      "benchmark positive", all(a > 0 for a in bs),
                      "ratio limit", lim, "limit bound", all(a >= 0 for a in ms),
                      "positive gamma at 5 and above", all(min(shifted(p)) > 0 for p in g),
                      flush=True)
                if min(ds) <= 0:
                    print("  discriminant(q=5,7,9,11,101):",
                          tuple(value(disc, n) for n in (5, 7, 9, 11, 101)), flush=True)

for eps in (-1, 1):
    run(eps)
```
