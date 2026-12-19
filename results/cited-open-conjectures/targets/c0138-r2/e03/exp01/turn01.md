```python
from math import gcd, isqrt
from fractions import Fraction

# Exhaust all four classes at each (ell,m) in these nested ranges.
L = 20_000_000
def depth(ell):
    return 128 if ell <= 100 else 32 if ell <= 10_000 else 8 if ell <= 1_000_000 else 1

prime = bytearray(b"\x01") * (L + 1)
prime[:2] = b"\x00\x00"
for i in range(2, isqrt(L) + 1):
    if prime[i]:
        prime[i*i::i] = bytes((L - i*i) // i + 1)

def lifted_root(ell, exponent):
    g = 3
    while True:
        x = pow(g, (ell - 1) // 8, ell)
        if pow(x, 4, ell) == ell - 1:
            break
        g += 1
    n, e = ell, 1
    while e < exponent:
        step = min(e, exponent - e)
        h = ell**step
        # h divides n. Inverse of 4*x^3 modulo h is -x/4.
        err, rem = divmod(x**4 + 1, n)
        assert rem == 0
        digit = (err * x * ((3*h + 1)//4)) % h
        x += n * digit
        n *= h
        e += step
    assert (x**4 + 1) % n == 0
    return x, pow(x, 3, n)

def band(ell, m):
    if m == 1:
        return "m=1, ell digits=" + str(len(str(ell)))
    return "m=2..8" if m <= 8 else "m=9..32" if m <= 32 else "m=33..128"

# A record is (numerator, denominator, ell, m, p); rank without rounding.
def larger(a, b):
    return b is None or a[0]*b[1] > b[0]*a[1]

counts, best_U, best_R = {}, {}, {}
nprimes = npowers = short = hits = 0
for ell in range(17, L + 1, 8):
    if not prime[ell]:
        continue
    nprimes += 1
    cap = depth(ell)
    x, y = lifted_root(ell, 4*cap)
    q = 1
    for m in range(1, cap + 1):
        npowers += 1
        q *= ell
        Q, q9 = q**4, q**9
        a, b = x % Q, y % Q
        roots = (a, Q-a, b, Q-b)
        assert len(set(roots)) == 4
        label = band(ell, m)
        counts[label] = counts.get(label, 0) + 4
        for p in roots:
            c = p**4 + 1
            k, rem = divmod(c, Q)
            assert rem == 0 and k >= 2
            # U=(p/q^(9/7))^(-7), R=min(p^4,kq^4)^2/P^3.
            u = (q9, p**7, ell, m, p)
            r = (p**5*q9, c**3, ell, m, p)
            if larger(u, best_U.get(label)):
                best_U[label] = u
            if larger(r, best_R.get(label)):
                best_R[label] = r
            short += u[0] > u[1]
            if r[0] > r[1]:
                hits += 1
                P = p*k*q
                assert gcd(p, k*q) == 1 and p**8 > P**3
                assert 2*q < 4*p**3  # Legendre via the difference of fourth powers
                print("HIT ell,m,p,q,k,P,M^2,P^3:", ell, m, p, q, k, P, p**8, P**3)

def floor_log2_ratio(a, b):
    e = a.bit_length() - b.bit_length()
    return e - int((a < (b << e)) if e >= 0 else ((a << -e) < b))

print("prime limit, primes, prime powers, roots, p^7<q^9, R>1:",
      L, nprimes, npowers, sum(counts.values()), short, hits)
for label in counts:
    u, r = best_U[label], best_R[label]
    print(label, "roots", counts[label], "min scaled p at (ell,m,p)", u[2:],
          "max R at", r[2:], "floor(log2 max R)", floor_log2_ratio(*r[:2]))

for name, records in (("max U", best_U), ("max R", best_R)):
    win = None
    for rec in records.values():
        if larger(rec, win):
            win = rec
    n, d, ell, m, p = win
    q = ell**m
    k = (p**4 + 1)//q**4
    P = p*k*q
    print(name, "=", Fraction(n, d), "ell,m,p,q,k,P =", (ell,m,p,q,k,P),
          "M^2 =", p**8, "P^3 =", P**3)
```
