```python
from fractions import Fraction
from math import gcd

def search():
    H, lo, hi = 10**32, 100001, 158489
    fifths = set()
    j = 1
    while j**5 <= H // lo**5:
        fifths.add(j**5)
        j += 1

    pairs = [0] * 17
    rational = eligible = convergents = wins = ties = 0
    best = [0, 1, None]
    best_cf = [0, 1, None]

    for t in range(1, 17):
        for v in range((lo + t - 1) // t, hi // t + 1):
            q = t * v
            q5 = q**5
            for h in range(10**6 // v + 1, H // (v * q5) + 1):
                if gcd(h, t) != 1:
                    continue
                pairs[t] += 1  # v = gcd(q,k), so no pair occurs twice.
                k = h * v
                if k in fifths:
                    rational += 1
                    continue
                T = k * q5
                kq = k * q
                r = int(q * k**0.2)  # Seed only; both endpoints are checked exactly.
                A = r**5
                while A > T:
                    r -= 1
                    A = r**5
                B = (r + 1)**5
                while B <= T:
                    r, A = r + 1, B
                    B = (r + 1)**5

                for p, power in ((r, A), (r + 1, B)):
                    if power > H or gcd(p, kq) != 1:
                        continue
                    eligible += 1
                    d = power - T
                    D = abs(d)
                    P = D * p * kq
                    n, m = min(power, T)**2, P**3
                    if n * best[1] > best[0] * m:
                        best[:] = n, m, (5, p, q, k, d)
                    if n == m:
                        ties += 1

                    # A convergent needs |p-q*k^(1/5)| < 1/q, hence D*q < 5*(p+1)^4.
                    is_cf = False
                    if D * q < 5 * (p + 1)**4:
                        b = pow(p, -1, q)
                        a = (p * b - 1) // q
                        # The two CF expansions of p/q give these open cylinder endpoints.
                        is_cf = ((p + a)**5 < k * (q + b)**5 and
                                 k * (2*q - b)**5 < (2*p - a)**5)
                    if is_cf:
                        convergents += 1
                        if n * best_cf[1] > best_cf[0] * m:
                            best_cf[:] = n, m, (5, p, q, k, d)
                    if n > m:
                        wins += 1
                        L = (2*p*q - 1)**5
                        C = k * (2*q*q)**5
                        U = (2*p*q + 1)**5
                        assert is_cf and L < C < U and D > 0
                        print("HIT (s,p,q,k,d), gcd, floor_root_k, surplus, Legendre margins:",
                              (5, p, q, k, d), gcd(p, kq), max(i for i in range(1, j) if i**5 < k),
                              n - m, C - L, U - C, flush=True)

    print("distinct pairs by t=1..16:", pairs[1:])
    print("total pairs, perfect-fifth pairs, irrational pairs:",
          sum(pairs), rational, sum(pairs) - rational)
    print("eligible brackets, eligible convergents, wins, ties:", eligible, convergents, wins, ties)
    for label, (n, m, obj) in (("brackets", best), ("convergents", best_cf)):
        if obj is None:
            print(label, "empty")
            continue
        _, p, q, k, d = obj
        C = k * (2*q*q)**5
        print(label, "(s,p,q,k,d):", obj, "t:", q // gcd(q, k),
              "P:", abs(d)*p*k*q, "R:", Fraction(n, m),
              "Legendre:", (2*p*q - 1)**5 < C < (2*p*q + 1)**5)

search()
```
