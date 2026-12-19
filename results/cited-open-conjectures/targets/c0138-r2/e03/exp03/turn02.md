```python
from array import array
from fractions import Fraction
from math import gcd, isqrt
from time import monotonic
from sympy import integer_nthroot

start = monotonic()
Q = 2**23
T = 10**24
phi = array("I", range(Q + 1))
for r in range(2, Q + 1):
    if phi[r] == r:
        for j in range(r, Q + 1, r):
            phi[j] -= phi[j] // r

spf = list(range(1025))
for r in range(2, 33):
    if spf[r] == r:
        for j in range(r*r, 1025, r):
            if spf[j] == j:
                spf[j] = r

# A unit fifth root modulo q^h is the reduction of the unique root
# modulo q^5. For R >= 1/T, p^8 < 2*T*q^12, since p^5-d > p^5/2.
# Choose h so that the entire possible numerator interval fits in q^h.
assert 2048**8 > 2*T
def scan(lo, hi, D, only_two=False):
    nq = units = short = congruent = retained = hits = 0
    best = None
    for q in range(lo | 1, hi + 1, 2):
        ph = phi[q]
        if q % 5 == 0 or ph % 5 == 0:
            continue
        nq += 1
        cap = 2048*q*(isqrt(q) + 1)
        m = q*q
        if cap >= m:
            m *= q
        assert cap < m and D**3 < q**4
        e = pow(5, -1, (m//q)*ph)
        if only_two:
            ds = (2,)
        else:
            roots = [0]*(D+1)
            roots[1] = 1
            units += 1  # d=1 gives p=1 below the cap.
            ds = range(2, D+1)
        for d in ds:
            r = spf[d]
            if r == d:
                p = 0 if q % d == 0 else pow(d, e, m)
            else:
                p = roots[r]*roots[d//r] % m
            if not only_two:
                roots[d] = p
            if p == 0:
                continue
            units += 1
            if not q < p <= cap or gcd(p, d) != 1:
                continue
            short += 1
            k, rem = divmod(p**5 - d, q**5)
            if rem or k < 2 or integer_nthroot(k, 5)[1]:
                continue
            congruent += 1
            U = k*q**5
            den = (d*p)**3 * U
            q12 = q**12
            if den > T*q12:
                continue
            P = d*p*k*q
            R = Fraction(q12, den)
            assert R == Fraction(U*U, P**3) and gcd(p, k*q) == 1
            assert (2*p*q-1)**5 < k*(2*q*q)**5
            retained += 1
            row = (R, q, d, p, k)
            if best is None or row > best:
                best = row
            if R > 1:
                hits += 1
                print("WITNESS q,d,p,k,M,P,M^2,P^3:", q,d,p,k,U,P,U*U,P**3, flush=True)
    print("q range, d range:", (lo, hi), ((2, 2) if only_two else (1, D)),
          "counts [q, units, short, eligible congruences, R>=10^-24, hits]:",
          [nq, units, short, congruent, retained, hits],
          "best retained (R,q,d,p,k):", best,
          "elapsed:", round(monotonic()-start, 1), flush=True)

scan(3073, 2**15, 1024)
scan(2**15+1, 2**18, 256)
scan(2**18+1, 2**20, 64)
scan(2**20+1, Q, 2, only_two=True)
```
