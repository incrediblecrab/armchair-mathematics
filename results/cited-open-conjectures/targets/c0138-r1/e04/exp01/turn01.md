```python
from functools import lru_cache
from fractions import Fraction
from math import gcd, isqrt

import numpy as np
from sympy import integer_nthroot


def search(s, qmax):
    C = 5000**3 * 5001**s
    exponent = s * (2*s - 6)
    D = 0
    cut = [0] * (qmax + 1)
    for q in range(2, qmax + 1):
        rhs = q**exponent
        while C * (D + 1)**(3*s) < rhs:
            D += 1
        cut[q] = D
    Dmax = D

    spf = list(range(qmax + 1))
    for r in range(2, isqrt(qmax) + 1):
        if spf[r] == r:
            for n in range(r*r, qmax + 1, r):
                if spf[n] == n:
                    spf[n] = r

    @lru_cache(None)
    def local(r, e):
        # Base roots modulo r. Reduced products fit int64 since r <= 100000.
        x = np.arange(1, r, dtype=np.int64)
        y = x*x % r
        y = y*y % r
        if s == 5:
            y = y*x % r
        base = {}
        for i in np.flatnonzero((y <= Dmax) | (y >= r - Dmax)):
            base.setdefault(int(y[i]), []).append(int(i) + 1)

        table = {}
        for d in range(-Dmax, Dmax + 1):
            roots = base.get(d % r, ())
            if not roots:
                continue
            m = r
            for _ in range(2*e - 1):
                lifted = []
                for a in roots:
                    digit = ((d - a**s) // m) % r
                    deriv = s * pow(a, s - 1, r) % r
                    if deriv:
                        lifted.append(a + m * (digit * pow(deriv, -1, r) % r))
                    elif digit == 0:
                        lifted.extend(a + m*t for t in range(r))
                roots = lifted
                if not roots:
                    break
                m *= r
            if roots:
                table[d] = tuple(roots)

        modulus = r**(2*e)
        if modulus <= 625:
            brute = {}
            for a in range(1, modulus):
                if a % r:
                    brute.setdefault(pow(a, s, modulus), []).append(a)
            for d in range(-Dmax, Dmax + 1):
                assert sorted(table.get(d, ())) == brute.get(d % modulus, [])
        return modulus, table

    active = signed = root_count = divisible = large_k = eligible = winners = 0
    best = None
    for q in range(2, qmax + 1):
        D = cut[q]
        if D == 0:
            continue
        active += 1
        signed += 2*D
        n = q
        factors = []
        while n > 1:
            r = spf[n]
            e = 0
            while n % r == 0:
                e += 1
                n //= r
            factors.append(local(r, e))

        factors.sort(key=lambda pair: len(pair[1]))
        m, first = factors[0]
        joins = []
        for h, tbl in factors[1:]:
            joins.append((m, h, pow(m, -1, h), tbl))
            m *= h
        assert m == q*q
        Q = q**s

        for d in range(-D, D + 1):
            roots = first.get(d, ())
            if not roots:
                continue
            for m0, h, inv, tbl in joins:
                other = tbl.get(d, ())
                if not other:
                    roots = ()
                    break
                roots = [a + m0 * (((b-a)*inv) % h)
                         for a in roots for b in other]
            root_count += len(roots)
            for p in roots:
                A = p**s
                T = A - d
                k, rem = divmod(T, Q)
                if rem:
                    continue
                divisible += 1
                if k < 5001:
                    continue
                large_k += 1
                if gcd(p, k) != 1 or integer_nthroot(k, s)[1]:
                    continue
                assert d and 0 < p < q*q and gcd(p, q) == 1
                eligible += 1
                M = min(A, T)
                P = abs(d)*p*k*q
                score = Fraction(M*M, P**3)
                # The two strict integer inequalities certify Legendre's criterion.
                L = (2*p*q - 1)**s
                V = k * (2*q*q)**s
                U = (2*p*q + 1)**s
                cert = L < V < U
                case = (s, q, p, k, d, M, P, score, cert)
                if best is None or score > best[0]:
                    best = (score, case)
                if M*M > P**3:
                    assert cert
                    winners += 1
                    print("WIN (s,q,p,k,d,M,P,R,Legendre):", case,
                          "certificate L < V < U:", (L, V, U), flush=True)

    print(dict(s=s, completed_q=(2, qmax), first_nonempty_q=next(
        (q for q in range(2, qmax+1) if cut[q]), None),
        max_abs_d=Dmax, nonempty_denominators=active, signed_defects=signed,
        unit_roots_mod_q2=root_count, divisible_by_qs=divisible,
        k_at_least_5001=large_k, coprime_irrational=eligible, winners=winners,
        best_in_cutoff=best[1] if best else None), flush=True)
    local.cache_clear()


search(4, 100000)
search(5, 3000)
```
