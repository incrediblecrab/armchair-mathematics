```python
from fractions import Fraction
from math import gcd

B, Q, L, H = 1 << 40, 158489, 100000, 10**32
lo, hi = 1000001, 9999999
assert 10**6 * Q**5 <= H < 10**6 * (Q + 1)**5
# q^(-8/3) < L^(-2), and L^(-2) + Q/B < 1/(2Q).
assert 2 * Q * (B + Q * L**2) < B * L**2

def closest(r):
    n, d = r, B
    p0, q0, p1, q1 = 0, 1, 1, 0
    while d:
        a, rem = divmod(n, d)
        q2 = q0 + a * q1
        if q2 > Q:
            t = (Q - q0) // q1
            u, v = p0 + t * p1, q0 + t * q1
            if abs(r*q1 - B*p1) * v <= abs(r*v - B*u) * q1:
                return p1, q1
            return u, v
        p0, q0, p1, q1 = p1, q1, p0 + a*p1, q2
        n, d = d, rem
    return p1, q1

def legendre(k, p, q):
    return (2*p*q - 1)**5 < k * (2*q*q)**5 < (2*p*q + 1)**5

def search():
    powers = {j**5 for j in range(16, 26)}
    assert 15**5 < lo <= min(powers) <= max(powers) <= hi < 26**5
    skipped = irrational = in_q = primitive = eligible = ties = wins = 0
    best_num, best_den, best = 0, 1, None

    # Initialize at k=lo-1, then reuse the preceding integer root.
    N = (lo - 1) << 200
    r = 16 * B
    while True:
        y = (4*r + N // r**4) // 5
        if y >= r:
            break
        r = y
    assert r**5 <= N < (r+1)**5

    for k in range(lo, hi + 1):
        N = k << 200
        r = (4*r + N // r**4) // 5
        while r**5 > N:
            r -= 1
        assert r**5 <= N < (r+1)**5

        if k in powers:
            assert r % B == 0 and (r // B)**5 == k
            skipped += 1
            continue
        irrational += 1
        p, q = closest(r)
        if k % 100003 == 0:
            assert Fraction(p, q) == Fraction(r, B).limit_denominator(Q)
        if q <= L:
            continue
        in_q += 1
        if gcd(p, k) != 1:
            continue
        primitive += 1
        A, T = p**5, k * q**5
        if max(A, T) > H:
            continue
        eligible += 1
        d = A - T
        M, P = min(A, T), abs(d)*p*k*q
        num, den = M*M, P**3
        if num * best_den > best_num * den:
            best_num, best_den = num, den
            best = (k, p, q, d, M, P)
        ties += num == den
        if num > den:
            assert gcd(p, q) == 1 and legendre(k, p, q)
            wins += 1
            print("WITNESS (s,k,p,q,d,M,P,M^2,P^3):",
                  (5, k, p, q, d, M, P, num, den), flush=True)

    assert skipped == len(powers) and skipped + irrational == hi - lo + 1
    print("radicands, perfect fifths, irrational reconstructions:",
          hi-lo+1, skipped, irrational)
    print("in denominator range, also coprime, also within height:",
          in_q, primitive, eligible)
    print("wins, ties:", wins, ties)
    if best is not None:
        k, p, q, d, M, P = best
        print("maximum among eligible reconstructions (k,p,q,d,M,P):", best)
        print("exact maximum M^2/P^3:", Fraction(best_num, best_den))
        print("maximizer certified convergent by Legendre:", legendre(k, p, q))

search()
```
