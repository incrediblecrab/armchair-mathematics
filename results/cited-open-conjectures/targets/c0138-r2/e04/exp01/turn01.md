```python
from math import gcd, isqrt
from fractions import Fraction

Q = 1 << 22
K = 1 << 20

def certified_prefix(k):
    bits = 96
    while True:
        S = 1 << bits
        L = isqrt(isqrt(k << (4 * bits)))
        # Both endpoints undergo the same CF steps until their digits differ.
        x, y, u, v = L, S, L + 1, S
        p0, p1, q0, q1 = 0, 1, 1, 0
        prefix = []
        while y and v:
            a, r = divmod(x, y)
            b, t = divmod(u, v)
            if min(a, b) * q1 + q0 > Q:
                return prefix
            if a != b:
                break
            p0, p1 = p1, a * p1 + p0
            q0, q1 = q1, a * q1 + q0
            if q1 >= 2:
                prefix.append((p1, q1))
            x, y, u, v = y, r, v, t
        bits *= 2

def search():
    radicands = convergents = eligible = larger_hits = 0
    best_num, best_den, best = 0, 1, None
    for k in range(2, K):
        if isqrt(isqrt(k))**4 == k:
            continue
        radicands += 1
        for p, q in certified_prefix(k):
            convergents += 1
            if gcd(p, k) != 1:
                continue
            eligible += 1
            V, U = p**4, k * q**4
            d = V - U
            M, c = min(V, U), max(V, U)
            P = abs(d) * p * k * q
            num, den = M*M, P**3
            if num > den:
                print("WITNESS (s,k,p,q,d,M,c,P,M^2,P^3):",
                      (4, k, p, q, d, M, c, P, num, den))
                return
            larger_hits += c*c > den
            if num * best_den > best_num * den:
                best_num, best_den = num, den
                best = (k, p, q, d, M, c, P)
    print("Completed 2 <= k <", K, "and 2 <= q <=", Q)
    print("irrational radicands, convergents, eligible, smaller hits, larger hits:",
          radicands, convergents, eligible, 0, larger_hits)
    print("Maximum smaller-numerator ratio:", Fraction(best_num, best_den))
    print("At (k,p,q,d,M,c,P):", best)

search()
```
