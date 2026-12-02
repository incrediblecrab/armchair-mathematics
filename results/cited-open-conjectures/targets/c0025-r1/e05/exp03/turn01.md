```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import factorial, gcd, lcm, prod

N = 12
M = 3 * lcm(*(l // (l & -l) for l in range(1, N + 1)))
threshold = Fraction(89, 325)

# Exponents modulo M label roots relative to one primitive M-th root.
# The unitary map on roots is x -> x^(-2); its square is F4-Frobenius.
cycles = [(l, j) for l in range(1, N + 1) for j in range(3)]
blocks = {}
degree = {}
for l, j in cycles:
    h = l & -l
    roots = {x for x in range(M) if l*x % M == j*(M//3)}
    assert len(roots)*h == l and h*sum(roots) % M == j*(M//3)
    out = []
    while roots:
        r = min(roots)
        x, d = r, 0
        while x in roots:
            roots.remove(x)
            d += 1
            x = -2*x % M
        assert x == r and degree.setdefault(r, d) == d
        out.append((r, h))  # one Jordan block of size h at each root in orbit r
    blocks[l, j] = tuple(out)

@cache
def primary_centralizer(d, parts):
    # Odd orbit: unitary factor over 2^d. Even orbit: paired GL factor.
    Q, eps = 2**d, (-1)**d
    A = sum(min(a, b) for a in parts for b in parts)
    mult = Counter(parts).values()
    return Q**(A - sum(m*(m+1)//2 for m in mult)) * prod(
        Q**i - eps**i for m in mult for i in range(1, m+1)
    )

def centralizer(key):
    parts = defaultdict(list)
    for r, h in key:
        parts[r].append(h)
    return prod(primary_centralizer(degree[r], tuple(v)) for r, v in parts.items())

def labeled_types(left, start=0, det=0, chosen=()):
    if not left:
        if det == 0:
            yield chosen
        return
    for i in range(start, len(cycles)):
        l, j = cycles[i]
        if l > left:
            break
        yield from labeled_types(left-l, i, (det+j) % 3, chosen+((l, j),))

results = {}
for n in (4, 6, 9, 12, 5, 7, 8, 10, 11):
    U = 2**(n*(n-1)//2) * prod(2**i - (-1)**i for i in range(1, n+1))
    H = 3**n * factorial(n)  # full monomial frame stabilizer
    assert U % H == 0 and U > H
    intersection = Counter()
    types = 0
    for t in labeled_types(n):
        types += 1
        key = tuple(sorted(block for cycle in t for block in blocks[cycle]))
        assert sum(degree[r]*h for r, h in key) == n
        z = prod((3*l)**m * factorial(m) for (l, j), m in Counter(t).items())
        assert H % z == 0
        intersection[key] += H // z
    assert sum(intersection.values()) == H // 3

    covered = 0
    for key, count in intersection.items():
        C = centralizer(key)
        assert U % C == 0
        fixed_frames, rem = divmod(count*C, H)
        assert rem == 0 and 1 <= fixed_frames <= U//H
        covered += U//C
    # SU is transitive on the same frames, and its center fixes every frame.
    center = gcd(n, 3)
    assert covered % center == 0
    delta = Fraction(U//3 - covered, U//3)
    assert 0 < delta < 1
    if n == 4:
        assert delta == Fraction(31, 80)
    results[n] = delta
    print(f"n={n} types={types} covered_U_classes={len(intersection)} "
          f"delta={delta} gap={delta-threshold} approx={float(delta):.8f}")
    if delta < threshold:
        print("COUNTEREXAMPLE:", n, "frame degree", U//H, "PSU order", U//(3*center),
              "PSU derangements", (U//3-covered)//center)
        print("Certificate: root modulus", M, "; (orbit minimum, block size) lists and |C_U|")
        for key in sorted(intersection):
            print(key, centralizer(key))
best = min(results, key=results.get)
print("Minimum:", best, results[best], "gap", results[best]-threshold)
```
