```python
from math import gcd, isqrt
from fractions import Fraction
from time import monotonic
from sympy import integer_nthroot
import numpy as np

# Extend d=2 alone to every admissible odd q <= 10^9. A divisor t of q
# inherits p^5 = 2 mod t^5. Its least root cannot exceed the actual p.
Q, T = 10**9, 10**9
C = int(integer_nthroot(T * Q**12 // 4, 8)[0])
# R=q^12/[8 p^3(p^5-2)] < q^12/(4p^8) when k>=2.
# Thus R>=1/T implies p<=C, and p>=q^5 is impossible even at q=3.
assert T < 4*3**28
start = monotonic()

def primes_to(n):
    f = bytearray(b"\1")*(n+1)
    f[:2] = b"\0\0"
    for r in range(2, isqrt(n)+1):
        if f[r]:
            f[r*r::r] = bytes((n-r*r)//r+1)
    return [r for r in range(3, n+1, 2) if f[r]]

small = primes_to(isqrt(Q))
mul5 = np.array([0, 0, 4, 2, 3], dtype=np.int64)
mul10 = np.array([0, 9, 0, 3, 0, 0, 0, 7, 0, 1], dtype=np.int64)
choices = []
prime_count = two_digit = 0

for lo in range(3, Q+1, 2**22):
    n = min(2**21, (Q-lo)//2+1)
    f = bytearray(b"\1")*n
    hi = lo+2*(n-1)
    for r in small:
        if r*r > hi:
            break
        j = max(r*r, ((lo+r-1)//r)*r)
        if j % 2 == 0:
            j += r
        i = (j-lo)//2
        if i < n:
            f[i::r] = bytes((n-1-i)//r+1)
    r = lo + 2*np.flatnonzero(np.frombuffer(f, dtype=np.uint8))
    r = r[(r != 5) & (r % 5 != 1)]
    if not len(r):
        continue
    prime_count += len(r)

    # Root y mod r, then one exact Hensel digit. All array products
    # are signed int64, bounded by 4*Q^2 < 2^63.
    e = (1 + mul5[r%5]*(r-1))//5
    y = np.ones_like(r)
    for b in range(int(e.max()).bit_length()-1, -1, -1):
        y = (y*y % r) << ((e >> b) & 1)
    y %= r
    a1, a0 = np.divmod(y*y, r)
    b1, b0 = np.divmod(a0*a0, r)
    b1 = (b1 + 2*a0*a1) % r
    c1, c0 = np.divmod(b0*y, r)
    assert np.all(c0 == 2)
    c1 = (c1 + b1*y) % r  # y^5 = 2 + r*c1 mod r^2
    inv10 = (1 + mul10[r%10]*r)//10
    h = (((r-c1)*y % r)*inv10) % r  # (5*y^4)^(-1) = y/10 mod r
    u = y + h*r
    keep = u <= C
    two_digit += int(np.count_nonzero(keep))
    for ell, u2 in zip(r[keep].tolist(), u[keep].tolist()):
        t = ell
        options = []
        while t <= Q:
            m = t**5
            if t == ell and ell**2 > C:
                # The root mod ell^2 is already the only possible p <= C.
                if pow(u2, 5, m) != 2:
                    break
                x = u2
            else:
                x = pow(2, pow(5, -1, (m//ell)*(ell-1)), m)
                if x > C:
                    break
            assert pow(x, 5, m) == 2 and x % ell**2 == u2
            options.append((t, m, x))
            t *= ell
        if options:
            choices.append(options)

print("Q,T,global numerator cap:", Q,T,C, flush=True)
print("eligible primes, roots mod ell^2 <= cap, surviving primes, prime powers:",
      prime_count, two_digit, len(choices), sum(map(len,choices)),
      "elapsed:", round(monotonic()-start,1), flush=True)

surviving = eligible = 0
retained = []
def visit(q, m, p, idx):
    global surviving, eligible
    if q > 1:
        surviving += 1
        assert m == q**5 and pow(p,5,m) == 2
        if p > q and p % 2:
            k = (p**5-2)//m
            if k >= 2:
                eligible += 1
                U = k*m
                den = 8*p**3*U
                if T*q**12 >= den:
                    P = 2*p*k*q
                    R = Fraction(U*U,P**3)
                    assert R == Fraction(q**12,den)
                    assert gcd(p,k*q) == 1 and not integer_nthroot(k,5)[1]
                    assert (2*p*q-1)**5 < k*(2*q*q)**5
                    retained.append((R,q,p,k,U,P,U*U,P**3))
    for i in range(idx,len(choices)):
        if q*choices[i][0][0] > Q:
            break
        for t, n, x in choices[i]:
            if q*t > Q:
                break
            a = p + m*(((x-p)*pow(m,-1,n)) % n)
            # Increasing a prime-power exponent cannot decrease the least
            # root, since the new modulus is a multiple of the old one.
            if a > C:
                break
            visit(q*t, m*n, a, i+1)

visit(1,1,0,0)
print("q with least root <= cap, passing p>q,p odd,k>=2:", surviving,eligible)
print("all R>=1/T (R,q,p,k,M,P,M^2,P^3):", sorted(retained,reverse=True))
print("strict hits:", sum(row[0]>1 for row in retained),
      "seconds:", round(monotonic()-start,1))
```
