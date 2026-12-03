```python
from fractions import Fraction
from math import gcd

L, Q, B = 10**5, 10**10, 1 << 70
K = 10**6

# For a witness, p > q > L, so p^(5/3) > 10^8.
# Thus q*|p/q - floor(B*k^(1/5))/B| < 1/(2Q).
# Every other reduced fraction of denominator <= Q is >= 1/(qQ) away
# from p/q, making the witness the unique closest bounded fraction.
assert L**5 > (10**8)**3
assert Fraction(Q, B) + Fraction(1, 2*L*10**8) < Fraction(1, 2*Q)

def floor_fifth_root(n):
    r = 1 << ((n.bit_length() + 4) // 5)
    while True:
        t = (4*r + n // r**4) // 5
        if t >= r:
            return r
        r = t

def certificate(k, p, q):
    A, T = p**5, k*q**5
    d, M = A - T, min(A, T)
    P = abs(d)*p*k*q
    legendre = (2*p*q - 1)**5 < k*(2*q*q)**5 < (2*p*q + 1)**5
    return dict(k=k, p=p, q=q, d=d, M=M, P=P, delta=M*M-P**3,
                R=str(Fraction(M*M, P**3)), gcd=gcd(p, k*q),
                legendre_certified=legendre)

powers = below = nonprimitive = eligible = equal = wins = 0
# Keep the best tested ratio in each of the two historical k ranges.
best = [None, None]
for k in range(2, K + 1):
    n = k << 350
    u = floor_fifth_root(n)
    u5 = u**5
    assert u5 <= n < (u + 1)**5
    if u5 == n:
        assert u % B == 0
        powers += 1
        continue

    f = Fraction(u, B).limit_denominator(Q)
    p, q = f.numerator, f.denominator
    if q <= L:
        below += 1
        continue
    if gcd(p, k*q) != 1:
        nonprimitive += 1
        continue

    eligible += 1
    A, T = p**5, k*q**5
    P = abs(A-T)*p*k*q
    num, den = min(A, T)**2, P**3
    delta = num - den
    if delta >= 0:
        equal += (delta == 0)
        wins += (delta > 0)
        cert = certificate(k, p, q)
        print("WIN" if delta > 0 else "EQUALITY", cert, flush=True)
        if delta > 0:
            assert cert["legendre_certified"]

    i = int(k > 5000)
    old = best[i]
    if old is None or num*old[1] > den*old[0]:
        best[i] = (num, den, k, p, q)

assert powers == 14
assert powers + below + nonprimitive + eligible == K - 1
print(dict(perfect_fifths=powers, irrational=K-1-powers,
           closest_q_at_most_100000=below, in_band_nonprimitive=nonprimitive,
           in_band_primitive=eligible, strict_wins=wins, equalities=equal))
for label, row in zip(("2..5000", "5001..1000000"), best):
    if row is not None:
        print("Best M²/P³ among tested reconstructions, k =", label,
              certificate(*row[2:]))
```
