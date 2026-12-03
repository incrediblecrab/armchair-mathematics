```python
from collections import Counter
from fractions import Fraction
from math import gcd, prod

def partitions(k, cap):
    if k == 0:
        yield ()
    for i in range(min(k, cap), 0, -1):
        for tail in partitions(k - i, i):
            yield (i,) + tail

def lines(q, rank, radical=0):
    if rank == 0:
        return 0
    return q**(2*radical + rank - 1) * (q**rank - (-1)**rank) // (q + 1)

def test(n, q):
    h = q + 1
    gu = q**(n*(n-1)//2) * prod(q**i - (-1)**i for i in range(1, n+1))
    su = gu // h
    degree = lines(q, n)
    orbits = []

    for d in range(1, n+1):
        Q = q**d
        M = Q - (-1)**d
        options = []
        for k in range(1, n//d + 1):
            for p in partitions(k, k):
                mult = Counter(p)
                # Wall's local centralizer: unitary for odd d, linear for even d.
                e = sum(min(a, b) for a in p for b in p)
                e -= sum(m*(m+1)//2 for m in mult.values())
                c = Q**e * prod(Q**j - (-1)**(d*j)
                                for m in mult.values() for j in range(1, m+1))
                rank = mult[1]
                fixed = lines(q, rank, len(p)-rank) if d == 1 else 0
                options.append((k*d, k, c, fixed))

        # In the cyclic group of order M, encode eigenvalues by exponents.
        # Choose its generator so its (M/h)-th power is a common generator of mu_h.
        seen = set()
        for x in range(M):
            if x in seen:
                continue
            orbit = []
            y = x
            while y not in seen:
                seen.add(y)
                orbit.append(y)
                y = -q*y % M
            assert y == x
            if len(orbit) != d:
                continue
            det, r = divmod(sum(orbit) % M, M//h)
            assert r == 0 and det == (-1)**(d+1)*x % h
            orbits.append((d, det, options))

    mass = [0]*h
    counts = Counter()

    def visit(start, remaining, det, centralizer, fixed):
        if remaining == 0:
            size, r = divmod(gu, centralizer)
            assert r == 0
            mass[det] += size
            if det == 0:
                counts["classes"] += 1
                counts["fixed_sum"] += size*fixed
                if fixed == 0:
                    counts["D"] += size
                    counts["derangement_classes"] += 1
                if fixed == degree:
                    counts["kernel"] += size
            return
        for i in range(start, len(orbits)):
            d, a, options = orbits[i]
            if d > remaining:
                break
            for dim, k, c, f in options:
                if dim > remaining:
                    break
                visit(i+1, remaining-dim, (det+k*a) % h, centralizer*c, fixed+f)

    visit(0, n, 0, 1, 0)
    assert mass == [su]*h
    assert counts["fixed_sum"] == su  # Burnside: exactly one orbit of lines.
    assert counts["kernel"] == gcd(n, h)
    D = counts["D"]
    delta = Fraction(D, su)
    print(f"(n,q)=({n},{q}) degree={degree} "
          f"GU_classes_in_SU={counts['classes']} derangement_classes={counts['derangement_classes']}")
    print(f"  determinant_one_mass={mass[0]} |SU|={su} D={D} delta={delta}")
    print(f"  325D-89|SU|={325*D-89*su} gap={delta-Fraction(89,325)}")

for n, q in [(6, 2), (9, 2), (4, 3), (6, 3)]:
    test(n, q)
```
