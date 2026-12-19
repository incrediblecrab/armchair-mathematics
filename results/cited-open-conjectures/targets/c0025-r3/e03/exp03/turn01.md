```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import groupby
from math import gcd, lcm, prod
from operator import itemgetter

N = 12
# Every root of t^ell-z has order dividing 3 times the odd part of ell.
M = 3 * lcm(*(ell // (ell & -ell) for ell in range(1, N + 1)))
rep, degree, det_exp = {}, {}, {}
for r in range(M):
    if r in rep:
        continue
    e, orbit = r, []
    while e not in rep:
        orbit.append(e)
        rep[e] = r
        e = -2 * e % M
    assert e == r
    degree[r] = len(orbit)
    det_exp[r] = sum(orbit) % M

# A type is a sorted tuple of (eigenvalue-orbit representative, block size).
# Ascending dimension allows any multiplicity of the current colored cycle.
types = [[set() for _ in range(3)] for _ in range(N + 1)]
types[0][0].add(())
for ell in range(1, N + 1):
    h = ell & -ell
    for k in range(3):
        roots = {rep[e] for e in range(M) if ell * e % M == k * (M // 3)}
        atom = tuple((r, h) for r in sorted(roots))
        assert sum(degree[r] * h for r in roots) == ell
        assert sum(det_exp[r] * h for r in roots) % M == k * (M // 3)
        for n in range(ell, N + 1):
            for a in range(3):
                types[n][(a + k) % 3].update(
                    tuple(sorted(t + atom)) for t in types[n - ell][a]
                )

@cache
def orbit_centralizer(d, blocks):
    q = 2**d
    mult = Counter(blocks)
    # sum min(x,y) over ordered block pairs equals sum of squared column lengths.
    power = sum(min(x, y) for x in blocks for y in blocks)
    power -= sum(m * (m + 1) // 2 for m in mult.values())
    return q**power * prod(
        q**i - (-1)**(d * i)
        for m in mult.values() for i in range(1, m + 1)
    )

def centralizer(t):
    return prod(
        orbit_centralizer(degree[r], tuple(h for _, h in group))
        for r, group in groupby(t, key=itemgetter(0))
    )

results = {}
first_hit = None
print("n | covered U-types of determinant one | exact delta | delta - 89/325")
for n in range(4, N + 1):
    hist = Counter(centralizer(t) for t in types[n][0])
    U = 2**(n * (n - 1) // 2) * prod(2**i - (-1)**i for i in range(1, n + 1))
    assert all(U % c == 0 for c in hist)
    S = sum(Fraction(3 * multiplicity, c) for c, multiplicity in hist.items())
    delta = results[n] = 1 - S
    PSU = U // (3 * gcd(n, 3))
    assert 0 < delta < 1 and (delta * PSU).denominator == 1
    print(n, len(types[n][0]), delta, delta - Fraction(89, 325), sep=" | ")
    if n == 4:
        print("n=4 covered U-centralizers (order, number of types):", sorted(hist.items()))
        print("n=4 PSU derangements / group order:", int(delta * PSU), "/", PSU)
    if first_hit is None and 325 * S > 236:
        first_hit = n

if first_hit is None:
    least = min(results.values())
    print("No counterexample. Exact minimum:", least,
          "at dimensions", [n for n in results if results[n] == least])
else:
    print("First counterexample:", first_hit, "root-exponent modulus:", M)
    for t in sorted(types[first_hit][0]):
        c = centralizer(t)
        print(t, "centralizer:", c, "covered weight:", Fraction(3, c))
```
