```python
from collections import Counter
from fractions import Fraction
from math import prod

def irreducibles(q, max_degree):
    factors = []
    for d in range(1, max_degree + 1):
        N = q**d - 1
        seen = bytearray(N)
        for k in range(N):
            if seen[k]:
                continue
            orbit = []
            j = k
            while not seen[j]:
                seen[j] = 1
                orbit.append(j)
                j = q*j % N
            if len(orbit) != d:
                continue
            # Exponents relative to a generator of F_(q^d)^*.
            dual = min(-j % N for j in orbit)
            kind = "I" if k == 0 else "U" if k == dual else "L"
            factors.append((d, kind, min(k, dual), int(k > dual)))
    return factors

def levi_forms(factors, left, start=0, form=()):
    if not left:
        yield form
        return
    for i in range(start, len(factors)):
        f = factors[i]
        if f[0] > left:
            break
        yield from levi_forms(factors, left - f[0], i, form + (f,))

def fuse(form):
    blocks = Counter((d, kind, k) for d, kind, k, side in form)
    # Exchanging one irreducible summand with its dual swaps d hyperbolic
    # pairs. A fixed hyperbolic plane permits correcting odd Dickson parity.
    parity = sum(d*side for d, kind, k, side in form) % 2
    if any(kind == "I" for d, kind, k in blocks):
        parity = 0
    return tuple(sorted((*key, n) for key, n in blocks.items())), parity

def so_plus(q, a):
    return q**(a*(a-1)) * (q**a - 1) * prod(q**(2*i) - 1 for i in range(1, a))

def centralizer(q, blocks):
    c = 1
    for d, kind, k, r in blocks:
        if kind == "I":
            c *= so_plus(q, r)
        else:
            unitary = kind == "U"
            Q, n = (q**(d//2), 2*r) if unitary else (q**d, r)
            c *= Q**(n*(n-1)//2) * prod(
                Q**i - ((-1)**i if unitary else 1) for i in range(1, n+1)
            )
    return c

for q, ranks in [(2, (3, 5, 7, 9, 11)), (4, (5, 7)), (8, (5,))]:
    factors = irreducibles(q, max(ranks))
    for m in ranks:
        fused = Counter(fuse(form) for form in levi_forms(factors, m))
        assert sum(fused.values()) == (q-1)*q**(m-1)
        orientations = Counter(blocks for blocks, parity in fused)
        assert all(n == (1 if any(b[1] == "I" for b in blocks) else 2)
                   for blocks, n in orientations.items())
        orders = Counter(centralizer(q, blocks) for blocks, parity in fused)
        F = sum(Fraction(n*(c & -c)**2, c) for c, n in orders.items())
        D = (1-F)*so_plus(q, m)
        assert D.denominator == 1 and 0 < F < 1
        if (m, q) == (3, 2):
            assert F == Fraction(32, 45)
        print(f"(m,q)=({m},{q})  Levi={sum(fused.values())}  G-classes={len(fused)}"
              f"  F={F}  delta={1-F}  below_bound={325*F > 236}")
        if (m, q) in [(3, 2), (5, 2)]:
            print("  degree =", prod(q**i+1 for i in range(1, m)),
                  " |G| =", so_plus(q, m), " derangements =", D)
            print("  (centralizer order, number of G-classes) =", sorted(orders.items()))
        if (m, q) == (5, 2):
            for (blocks, parity), n in sorted(fused.items()):
                print(" ", blocks, "parity", parity, "Levi forms", n,
                      "centralizer", centralizer(q, blocks))
```
