```python
from fractions import Fraction
from heapq import heappush, heapreplace
from math import gcd, isqrt
from time import monotonic
from sympy import integer_nthroot

start = monotonic()
FULL, EXT, SMALL_D = 3072, 32768, 64
T = 10**9  # Retain every R >= 1/T, not just witnesses.
dmax = integer_nthroot(FULL**4 - 1, 3)[0]
spf = list(range(dmax + 1))
for r in range(2, isqrt(dmax) + 1):
    if spf[r] == r:
        for j in range(r*r, dmax + 1, r):
            if spf[j] == j:
                spf[j] = r

phi = list(range(EXT + 1))
for r in range(2, EXT + 1):
    if phi[r] == r:
        for j in range(r, EXT + 1, r):
            phi[j] -= phi[j] // r

# Per band: number of moduli, unit defects, eligible least roots
# reaching 1/T, and strict hits.
counts = [[0]*4 for _ in range(2)]
top = {}
hits = []
for q in range(3, EXT + 1, 2):
    modulus = q**5
    totient = q**4 * phi[q]
    if totient % 5 == 0:
        continue
    band = int(q > FULL)
    counts[band][0] += 1
    lim = SMALL_D if band else integer_nthroot(q**4 - 1, 3)[0]
    e = pow(5, -1, totient)
    q12 = q**12
    # For p > q and d^3 < q^4, p^5-d > p^5/2.
    # Hence R >= 1/T requires p^8 < 2*T*q^12.
    pcap = integer_nthroot(2*T*q12, 8)[0]
    roots = [0]*(lim + 1)
    roots[1] = 1
    units = 1
    for d in range(2, lim + 1):
        r = spf[d]
        if r == d:
            p = 0 if q % r == 0 else pow(d, e, modulus)
        else:
            p = roots[r] * roots[d//r] % modulus
        roots[d] = p
        if not p:
            continue
        units += 1
        if not q < p <= pcap or gcd(p, d) != 1:
            continue
        U = p**5 - d
        den = (d*p)**3 * U
        if U < 2*modulus or T*q12 < den:
            continue
        k, rem = divmod(U, modulus)
        assert rem == 0 and gcd(p, k*q) == 1
        assert not integer_nthroot(k, 5)[1]
        assert (2*p*q - 1)**5 < k*(2*q*q)**5  # Legendre
        P = d*p*k*q
        R = Fraction(q12, den)
        assert R == Fraction(U*U, P**3)
        counts[band][2] += 1
        group = (band, "d<=16" if d <= 16 else "d>=17")
        row = (R, q, d, p, k)
        best = top.setdefault(group, [])
        if len(best) < 3:
            heappush(best, row)
        elif row > best[0]:
            heapreplace(best, row)
        if R > 1:
            counts[band][3] += 1
            hits.append((q, d, p, k, U, P, U*U, P**3))
    counts[band][1] += units

print("full q <=", FULL, "; extension q <=", EXT, "d <=", SMALL_D)
print("counts [moduli, unit defects, R>=1/10^9, R>1]:", counts)
for group, rows in sorted(top.items()):
    print(group, "top (R,q,d,p,k):", sorted(rows, reverse=True))
print("witnesses (q,d,p,k,M,P,M^2,P^3):", hits)
print("seconds:", round(monotonic() - start, 2))
```
