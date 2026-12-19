```python
from math import gcd
from fractions import Fraction
from sympy import integer_nthroot

def search(s):
    hits = [0] * (s + 1)  # hits[e] counts (q,p,d) with q**e dividing p**s-d
    units = eligible = high_region = wins = 0
    best = None

    for q in range(2, 4097):
        h = gcd(s, q)
        m = q // h
        powers = [q**e for e in range(s + 1)]
        small = set() if q <= 32 else None

        for r in range(1, q):
            if gcd(r, q) != 1:
                continue
            units += 1
            t = r**(s - 1)
            b, a = divmod(r * t, q)
            # d = a+j*q, j in {-2,-1,0,1}; the lift exists iff j == b mod h.
            inv = pow((s // h) * t, -1, m) if m > 1 else 0
            for j in range(-2 + (b + 2) % h, 2, h):
                d = a + j*q
                u0 = ((j - b) // h * inv) % m
                for u in range(u0 or m, q, m):
                    p = r + u*q
                    hits[2] += 1
                    if small is not None:
                        small.add((p, d))
                    A = p**s
                    T = A - d
                    if T % powers[3]:
                        continue
                    hits[3] += 1
                    for e in range(4, s + 1):
                        if T % powers[e]:
                            break
                        hits[e] += 1
                    else:
                        k = T // powers[s]
                        print("full (s,p,q,k,d):", (s, p, q, k, d), flush=True)
                        if k < 2 or gcd(p, k) != 1 or integer_nthroot(k, s)[1]:
                            continue
                        # Exact Legendre certificate: |k**(1/s)-p/q| < 1/(2*q*q).
                        assert (2*q*p - 1)**s < k*(2*q*q)**s < (2*q*p + 1)**s
                        eligible += 1
                        high_region += 8*p**3*k >= q**(2*s - 6)
                        M, P = min(A, T), abs(d)*p*k*q
                        R = Fraction(M*M, P**3)
                        record = (p, q, k, d, M, P, M*M - P**3)
                        if best is None or R > best[0]:
                            best = (R, record)
                        if R > 1:
                            wins += 1
                            print("WIN (p,q,k,d,M,P,M²-P³):", record, flush=True)

        if small is not None:
            # Independent check of every two-digit lift, including singular branches.
            direct = set()
            for p in range(q + 1, q*q):
                if gcd(p, q) == 1:
                    a = pow(p, s, q*q)
                    for d in range(-2*q + 1, 2*q):
                        if (a - d) % (q*q) == 0:
                            direct.add((p, d))
            assert direct == small, (s, q, direct ^ small)

    print("s =", s, "unit residues =", units,
          "divisibilities by exponent =", dict(enumerate(hits[2:], 2)),
          "eligible =", eligible, "eligible in high region =", high_region,
          "wins =", wins, "best (R,(p,q,k,d,M,P,M²-P³)) =", best, flush=True)

for s in (7, 9):
    search(s)
```
