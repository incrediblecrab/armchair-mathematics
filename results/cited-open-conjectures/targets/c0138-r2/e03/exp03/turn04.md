```python
from fractions import Fraction
from math import gcd, isqrt
from time import monotonic
from sympy import integer_nthroot

# Close the k <= 2^23 complement of turn 3, and extend that side to q <= 2^24.
start = monotonic()
K, Q, B = 2**23, 2**24, 52
S = 1 << B
prime = bytearray(b"\1") * (Q + 1)
prime[:2] = b"\0\0"
for r in range(2, isqrt(Q) + 1):
    if prime[r]:
        prime[r*r::r] = bytes((Q-r*r)//r + 1)
ok = bytearray(b"\1") * (Q + 1)
for r in (2, 5):
    ok[0::r] = bytes(Q//r + 1)
for r in range(11, Q + 1, 10):
    if prime[r]:
        ok[r::r] = bytes(Q//r)
del prime
fifths = {i**5 for i in range(1, integer_nthroot(K, 5)[0] + 1)}

def scan(klo, khi, lo, hi):
    # For R >= 1/3 we necessarily have d^3 < q^4 since 3^5 < 2^8.
    # In fact scan every positive d with d^3 < q^4, regardless of R.
    # Let A=floor(S*alpha). Then
    # 0 < S*p-A*q < q + S/(5*q^(8/3)) <= q + guard.
    # Also q^2*(p/q-A/S) < 1/5 + Q^2/S < 1/2. Thus p/q must
    # be an upper convergent of the *exact rational* A/S.
    assert 10*Q**2 < 3*S
    guard = S//(5*integer_nthroot(lo**8, 3)[0]) + 1
    nk = short = defects = retained = hits = 0
    best = None
    for k in range(klo, khi + 1):
        if k in fifths:
            continue
        nk += 1
        z = k << (5*B)
        seed = int(k**0.2 * S)
        A = (4*seed + z//seed**4)//5
        if A**5 > z:
            A -= 1
        assert A**5 <= z < (A+1)**5  # floating seed never decides an endpoint
        v0, v1, q0, q1 = S, A % S, 0, 1
        while v1:
            a, r = divmod(v0, v1)
            q = q0 + a*q1
            if q > hi or not r:
                break
            if q >= lo and r < q + guard and ok[q]:
                short += 1
                p = (A*q + r) >> B
                assert S*p - A*q == r
                U = k*q**5
                d = p**5 - U
                if d > 0 and d**3 < q**4 and gcd(p, k) == 1:
                    defects += 1
                    P = d*p*k*q
                    R = Fraction(U**2, P**3)
                    assert R == Fraction(q**12, (d*p)**3*U)
                    assert gcd(d,q) == gcd(p,q) == 1
                    assert (2*p*q-1)**5 < k*(2*q*q)**5
                    row = (R, q, d, p, k)
                    if best is None or row > best:
                        best = row
                    retained += 3*R >= 1
                    if R > 1:
                        hits += 1
                        print("WITNESS (R,q,d,p,k),M,P,M^2,P^3:",
                              row, U, P, U**2, P**3, flush=True)
            a, t = divmod(v1, r)
            q2 = q1 + a*q
            if q2 >= hi:
                break
            v0, v1, q0, q1 = r, t, q, q2
    print("k, q ranges:", (klo,khi), (lo,hi),
          "[irrational k,short upper convergents,eligible defects,R>=1/3,hits]:",
          [nk,short,defects,retained,hits], "best (R,q,d,p,k):", best,
          "elapsed:", round(monotonic()-start,1), flush=True)
    return best

assert scan(109,109,9,9) == (Fraction(4782969,10609624),9,2,23,109)
for lo, hi in [(2,2**18), (2**18+1,2**20), (2**20+1,2**22), (2**22+1,K)]:
    scan(lo,hi,3073,Q)
```
