```python
from math import gcd, isqrt
from fractions import Fraction

H = 10**30

def iroot(n, s):
    if s == 4:
        return isqrt(isqrt(n))
    if s == 6:
        return iroot(isqrt(n), 3)
    x = 1 << ((n.bit_length() + s - 1) // s)
    while True:
        y = ((s - 1)*x + n // x**(s - 1)) // s
        if y >= x:
            return x
        x = y

def certified_convergents(k, s, qmax):
    # Only use partial quotients shared by both exact dyadic endpoints.
    bits = 96
    while True:
        B = 1 << bits
        L = iroot(k << (s*bits), s)
        u, v, w, z = L, B, L + 1, B
        h0, h1, t0, t1 = 0, 1, 1, 0
        out = []
        while v and z:
            a, r = divmod(u, v)
            b, t = divmod(w, z)
            if a != b:
                break
            h, q = a*h1 + h0, a*t1 + t0
            if q > qmax:
                return out
            out.append((h, q, h1, t1))
            h0, h1, t0, t1 = h1, h, t1, q
            u, v, w, z = v, r, z, t
        bits *= 2

for s, qmin, K in (
    (4, 2**22 + 1, H // (2**22 + 1)**4),
    (5, 2**17 + 1, H // (2**17 + 1)**5),
    (6, 2, 10**6 - 1),
):
    rational = {j**s for j in range(2, iroot(K, s) + 1)}
    best_n, best_z, best = 0, 1, None
    tested = [0, 0]
    hits = 0
    for k in range(2, K + 1):
        if k in rational:
            continue
        qmax = iroot(H // k, s)
        for p, q, prevp, prevq in certified_convergents(k, s, qmax):
            if q < qmin or p <= q or gcd(p, k) != 1:
                continue
            A, U = p**s, k*q**s
            if A > H:
                continue
            d = A - U
            M, P = min(A, U), abs(d)*p*k*q
            n, z = M*M, P**3
            tested[d > 0] += 1
            if n*best_z > best_n*z:
                best_n, best_z, best = n, z, (p, q, k, d, M, P)
            if n > z:
                # The root lies between p/q and the other cylinder endpoint.
                e = (p + prevp)**s - k*(q + prevq)**s
                assert d*e < 0 and abs(p*prevq - q*prevp) == 1
                hits += 1
                print("HIT (s,p,q,k,d,M,P,M^2,P^3,prevp,prevq,e)",
                      (s,p,q,k,d,M,P,n,z,prevp,prevq,e), flush=True)
    print("s", s, "qmin", qmin, "K", K, "irrational radicands", K-1-len(rational),
          "eligible (negative,positive)", tuple(tested), "hits", hits,
          "max R", Fraction(best_n,best_z), "(p,q,k,d,M,P)", best, flush=True)
```
