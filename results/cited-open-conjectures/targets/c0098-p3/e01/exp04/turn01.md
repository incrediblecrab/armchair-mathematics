```python
from collections import Counter
from itertools import combinations, product
from math import isqrt

primes = [p for p in range(5, 102) if all(p % d for d in range(2, isqrt(p) + 1))]

def rank_mod(rows, p):
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            c = row[j] % p
            if not c:
                continue
            if j not in pivots:
                inv = pow(c, -1, p)
                pivots[j] = [v * inv % p for v in row]
                break
            row = [(v - c * w) % p for v, w in zip(row, pivots[j])]
    return len(pivots)

block_tests = monomial_tests = 0
nullities = set()
for p in primes:
    pairs = [(x, y, (x + y) % p, pow(y - x, -1, p))
             for x, y in combinations(range(p), 2)]

    def directions(f):
        # The omitted first coordinate of each normalized difference is 1.
        return {(s, (f[y] - f[x]) * inv % p) for x, y, s, inv in pairs}

    # D <= p forces equal height slopes for the pairs a +/- 1 and a +/- 2.
    rows = []
    for a in range(p):
        row = [0] * p
        for offset, coeff in [(2, 1), (-2, -1), (1, -2), (-1, 2)]:
            row[(a + offset) % p] += coeff
        rows.append(row)
    nullities.add(p - rank_mod(rows, p))

    for r in range(1, (p + 1) // 2):
        f = tuple(int(x < r) for x in range(p))
        D = directions(f)
        missing = set(range(p)) - {s for s, h in D if h == 0}
        assert missing == ({p - 2, p - 1} if 2*r == p-1 else set()), (p, r, missing)
        assert sum(h != 0 for s, h in D) == r * (p-r), (p, r, len(D))
        block_tests += 1

    for k in range(3, p):
        D = directions(tuple(pow(x, k, p) for x in range(p)))
        assert len(D) > p, (p, k, sorted(D))
        monomial_tests += 1

    if p in (5, 7):
        # Subtract the unique quadratic matching f at 0,1,2. This is
        # an affine shear (x,y,z) -> (x,y,z-A-Bx-Cy), preserving counts.
        hist = Counter()
        for tail in product(range(p), repeat=p-3):
            f = (0, 0, 0) + tail
            n = len(directions(f))
            if any(tail):
                hist[n] += 1
                if n <= p:
                    print("COUNTEREXAMPLE:", p, f, sorted(directions(f)))
            else:
                assert n == p
        print("p =", p, "nonplanar normalized lifts by direction count:", sorted(hist.items()))

print("Primes:", primes)
print("Nullities of the two-spacing constraint matrix:", sorted(nullities))
print("Verified block counts:", block_tests, "; nonquadratic monomials checked:", monomial_tests)
```
