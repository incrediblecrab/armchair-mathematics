```python
from collections import defaultdict
from fractions import Fraction as F
from math import gcd, lcm, prod

def group_order(m, q, sign):
    # sign +1: GL_m(q); sign -1: full unitary group U_m(q).
    return q**(m * (m - 1) // 2) * prod(q**i - sign**i for i in range(1, m + 1))

def determinant_one_spectrum(n, r):
    # Eigenvalues are represented by exponents modulo M. Rational semisimple
    # classes correspond to multiplicities of orbits under x -> r*x,
    # with r=4 for GL(4) and r=-2 for U(2).
    q, sign = abs(r), 1 if r > 0 else -1
    periods = [abs(r**d - 1) for d in range(1, n + 1)]
    M = lcm(*periods)
    unseen = {x for p in periods for x in range(0, M, M // p)}
    dp = {(0, 0, 1, 0): F(1)}
    while unseen:
        x = min(unseen)
        orbit = []
        y = x
        while y in unseen:
            unseen.remove(y)
            orbit.append(y)
            y = r * y % M
        assert y == x
        d, t = len(orbit), M // gcd(M, x)
        Q, s = q**d, sign**d
        nxt = defaultdict(F, dp)
        for m in range(1, n // d + 1):
            # For this semisimple primary component, count every commuting
            # unipotent: class mass = (# unipotents in centralizer)/|centralizer|.
            weight = F(Q**(m * (m - 1)), group_order(m, Q, s))
            for (dim, det, odd, k), mass in dp.items():
                if dim + d*m <= n:
                    key = (dim + d*m, (det + m*sum(orbit)) % M,
                           lcm(odd, t), k + m*(d == 3 and t == 9))
                    nxt[key] += mass * weight
        dp = nxt
    assert sum(v for (dim, det, odd, k), v in dp.items() if dim == n) == 1
    spectrum = {(odd, k): v*(q-sign) for (dim, det, odd, k), v in dp.items()
                if dim == n and det == 0}
    assert sum(spectrum.values()) == 1
    return spectrum

sl = determinant_one_spectrum(3, 4)
su = determinant_one_spectrum(6, -2)
print("Odd parts in SL_3(4):", sorted({odd for odd, k in sl}))
# Every element of the unordered-pair stabilizer squares into SL_3(4),
# and squaring preserves the odd part of an element's order.
assert all(odd % 9 and odd % 11 for odd, k in sl)

mass11 = sum(v for (odd, k), v in su.items() if odd % 11 == 0)
by_k = defaultdict(F)
for (odd, k), v in su.items():
    if odd % 9 == 0:
        by_k[k] += v
overlap = sum(v for (odd, k), v in su.items() if odd % 99 == 0)
floor = mass11 + sum(by_k.values()) - overlap
print("11-divisible mass:", mass11)
print("9-divisible mass by multiplicity of primitive-9 cubic orbits:",
      {k: str(v) for k, v in sorted(by_k.items())})
print("Overlap:", overlap, "union:", floor, "margin:", floor - F(89, 325))

cover = group_order(6, 2, -1) // 3
preimage = 2 * (group_order(3, 4, 1) // 3)
G = cover // 3
assert cover % preimage == 0
Dmin = floor * G
assert Dmin.denominator == 1
print("|SU|, |stabilizer preimage|, degree:", cover, preimage, cover // preimage)
print("|PSU|, certified derangements, 325*Dmin-89*|PSU|:",
      G, Dmin, 325*Dmin - 89*G)
```
