```python
from functools import cache
from itertools import product
from fractions import Fraction
from math import gcd, prod
from sympy import integer_nthroot

QMAX = 4096
D = tuple(range(-16, 0)) + tuple(range(1, 17))
factors = [[] for _ in range(QMAX + 1)]
for ell in range(2, QMAX + 1):
    if not factors[ell]:
        for q in range(ell, QMAX + 1, ell):
            t, e = q, 0
            while t % ell == 0:
                t //= ell
                e += 1
            factors[q].append((ell, e))

overall = [None, None]
seen_reyssat = False
for s in range(4, 9):
    @cache
    def base(ell):
        buckets = {d % ell: [] for d in D if d % ell}
        for x in range(1, ell):
            bucket = buckets.get(pow(x, s, ell))
            if bucket is not None:
                bucket.append(x)
        return buckets

    @cache
    def local(ell, e, d):
        roots = base(ell)[d % ell]
        m = ell
        for _ in range(1, s * e):
            nxt = []
            for x in roots:
                b = ((d - x**s) // m) % ell
                a = s * pow(x, s - 1, ell) % ell
                if a:
                    nxt.append(x + m * ((b * pow(a, -1, ell)) % ell))
                elif b == 0:
                    nxt.extend(x + m * j for j in range(ell))
            roots = nxt
            m *= ell
        # Independent cardinality check from the unit group modulo m.
        if ell != 2:
            phi = (m // ell) * (ell - 1)
            h = gcd(s, phi)
            expected = h if pow(d, phi // h, m) == 1 else 0
        elif s % 2:
            expected = 1
        else:
            h = gcd(s, m // 4)
            expected = 2 * h if d % (4 * h) == 1 else 0
        assert len(set(roots)) == len(roots) == expected
        assert all(0 < x < m and pow(x, s, m) == d % m for x in roots)
        return tuple(roots)

    best = [None, None]
    nroots = nsmall = nvalid = nlarge = nlegfail = nhits = 0
    for q in range(2, QMAX + 1):
        Q = q**s
        mods = [ell**(e*s) for ell, e in factors[q]]
        weights = [(Q // m) * pow(Q // m, -1, m) for m in mods]
        for d in D:
            if gcd(d, q) != 1:
                continue
            lists = [local(ell, e, d) for ell, e in factors[q]]
            n = prod(map(len, lists))
            nroots += n
            if not n:
                continue
            if len(lists) == 1:
                reps = lists[0]
            else:
                parts = [tuple((w*x) % Q for x in xs)
                         for w, xs in zip(weights, lists)]
                reps = (sum(t) % Q for t in product(*parts))
            limit = (Q // q - 1) // abs(d)
            for p in reps:
                if p > limit:
                    continue
                nsmall += 1
                A = p**s
                k, rem = divmod(A - d, Q)
                assert rem == 0 and gcd(p, q) == 1
                if k < 2 or gcd(p, k) != 1 or integer_nthroot(k, s)[1]:
                    continue
                nvalid += 1
                nlarge += int(k > 2048)
                M, P = min(A, k*Q), abs(d)*p*k*q
                R = Fraction(M*M, P**3)
                L, C, U = (2*p*q-1)**s, k*(2*q*q)**s, (2*p*q+1)**s
                leg = L < C < U
                nlegfail += int(not leg)
                obj = (s, k, p, q, d, M, P)
                if (s, k, p, q, d) == (5, 109, 23, 9, 2):
                    assert R == Fraction(4782969, 10609624) and leg
                    seen_reyssat = True
                if R > 1:
                    nhits += 1
                    print("HIT", obj, "delta", M*M-P**3,
                          "Legendre sides", (L, C, U), "certified", leg, flush=True)
                for i in range(1 + int(k > 2048)):
                    if best[i] is None or R > best[i][0]:
                        best[i] = (R, obj, leg)
                    if overall[i] is None or R > overall[i][0]:
                        overall[i] = (R, obj, leg)
    print("s", s, "CRT roots / pass size / eligible / k>2048 / fail Legendre / hits:",
          nroots, nsmall, nvalid, nlarge, nlegfail, nhits,
          "\nbest all and k>2048:", best, flush=True)
    local.cache_clear()
    base.cache_clear()

assert seen_reyssat
print("Overall best all and k>2048:", overall)
```
