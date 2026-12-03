```python
from fractions import Fraction
from math import gcd

K = (6, 10, 14, 15, 21)
B = 1 << 160

def log_bounds(a, b):
    # log(a/b) = 2 atanh(z); bound the positive tail by a geometric series.
    z = Fraction(a - b, a + b)
    assert 0 <= z <= Fraction(1, 3)
    z2, term, lower = z*z, z, Fraction(0)
    for j in range(80):
        lower += 2*term / (2*j + 1)
        term *= z2
    return lower, lower + 2*term / (161*(1 - z2))

l2, u2 = log_bounds(2, 1)
logs = {}
for k in K:
    e = k.bit_length() - 1
    l, u = log_bounds(k, 1 << e)
    l, u = B*(e*l2 + l), B*(e*u2 + u)
    n = l.numerator // l.denominator
    assert n <= l <= u < n + 1
    logs[k] = n  # log(k) lies in [n/B, (n+1)/B].

print("k eligible integer_intervals exponents_tested wins ties "
      "min_clearance_floor_in_1e-12_exponent_units nearest_(q,s)")
for k, n in logs.items():
    eligible = intervals = tested = wins = ties = 0
    best_num = best_den = best_pair = None
    for q in range(10_000, 250_001):
        p = q + 1
        if gcd(p, k) != 1:
            continue
        eligible += 1
        q2 = q*q
        q6 = q2**3
        # The fourth and fifth Taylor sums are t/(12q^4) and
        # (5qt+12)/(60q^5), respectively. Divide outward, including endpoints.
        t = ((12*q - 6)*q + 4)*q - 3
        ln, ld = 60*(n*q6 - B), B*q*(5*q*t + 12)
        un, ud = 12*((n + 1)*q6 + B), B*q2*t
        assert 0 < ln*ud <= un*ld
        lf, lr = divmod(ln, ld)
        uf, ur = divmod(un, ud)
        first, last = lf + (lr != 0), uf
        if first <= last:
            intervals += 1
            cn, cd, near = 0, 1, first
        elif lr*ud <= (ud - ur)*ld:
            cn, cd, near = lr, ld, lf
        else:
            cn, cd, near = ud - ur, ud, uf + 1
        if best_den is None or cn*best_den < best_num*cd:
            best_num, best_den, best_pair = cn, cd, (q, near)

        for s in range(max(12, first), last + 1):
            tested += 1
            A, T = p**s, k*q**s
            D = abs(A - T)
            M, P = min(A, T), D*p*k*q
            delta = M*M - P**3
            wins += delta > 0
            ties += delta == 0
            print("retained (k,p,q,s), sign(M^2-P^3):",
                  (k, p, q, s), (delta > 0) - (delta < 0))
            if delta > 0:
                # The power-difference factorization then certifies
                # |p/q - k^(1/s)| <= D/(q*p^(s-1)) < 1/(2q^2).
                assert D > 0 and 2*q*D*p < A
    print(k, eligible, intervals, tested, wins, ties,
          10**12*best_num // best_den, best_pair)
```
