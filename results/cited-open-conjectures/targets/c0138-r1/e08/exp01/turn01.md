```python
from math import gcd, isqrt
from fractions import Fraction
from sympy import integer_nthroot

def denominator_sieve(first, last):
    C = 5000**3 * 5001**5
    Dmax = 0
    units = small = soluble = branches = singular_branches = 0
    bounded = divisible = high_k = eligible = wins = 0
    best = None

    for q in range(first, last + 1):
        while (Dmax + 1)**15 * C < q**20:
            Dmax += 1
        assert Dmax**15 * C < q**20 <= (Dmax + 1)**15 * C
        assert 2 * Dmax < q
        pmax = isqrt(q**3 - 1)
        q5 = q**5
        g = gcd(5, q)
        modulus = q // g

        for r in range(1, q):
            if gcd(r, q) != 1:
                continue
            units += 1
            r4 = r**4
            r5 = r4 * r
            d = r5 % q
            if 2*d > q:
                d -= q
            D = abs(d)
            if not 0 < D <= Dmax:
                continue
            small += 1

            rhs = (d - r5) // q
            if rhs % g:
                continue
            soluble += 1
            branches += g
            if g == 5:
                singular_branches += g
            # One class mod q/g represents all g solutions mod q.
            t0 = ((rhs // g) * pow((5 // g) * r4, -1, modulus)) % modulus
            for t in range(t0, (pmax - r) // q + 1, modulus):
                bounded += 1
                p = r + t*q
                A = p**5
                k, rem = divmod(A - d, q5)
                if rem:
                    continue
                divisible += 1
                if k < 5001:
                    continue
                high_k += 1
                if gcd(p, k) != 1 or integer_nthroot(k, 5)[1]:
                    continue
                # Exact Legendre certificate, not a floating-point root test.
                assert (2*p*q - 1)**5 < k*(2*q*q)**5 < (2*p*q + 1)**5
                eligible += 1
                T = k*q5
                M, P = min(A, T), D*p*k*q
                R = Fraction(M*M, P**3)
                rec = (R, p, q, k, d, M, P)
                if best is None or R > best[0]:
                    best = rec
                if M*M > P**3:
                    wins += 1
                    print("WIN (p,q,k,d,A,T,M,P,M²,P³):",
                          (p, q, k, d, A, T, M, P, M*M, P**3), flush=True)

    print({"q": (first, last), "max_D_allowed": Dmax, "units": units,
           "defect_filter": small, "soluble_residues": soluble,
           "branches_mod_q": branches, "branches_at_5_dividing_q": singular_branches,
           "bounded_p": bounded, "q5_divisible": divisible, "k>=5001": high_k,
           "eligible": eligible, "wins": wins, "best_survivor": best}, flush=True)

denominator_sieve(2, 3000)
denominator_sieve(3001, 10000)
```
