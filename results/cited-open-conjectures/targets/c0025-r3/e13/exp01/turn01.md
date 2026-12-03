```python
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import gcd

BOUND = Fraction(89, 325)

@cache
def extend_mask(mask, step, count):
    for _ in range(count):
        mask |= mask << step
    return mask

def compute(N, ranks):
    odd_U = [1]
    orbits, stop = [], [0]
    for ell in range(1, N + 1):
        M = 2**ell - (-1)**ell
        odd_U.append(odd_U[-1] * M)
        seen = bytearray(M)
        options = {}
        for a in range(M):
            if seen[a]:
                continue
            b, length = a, 0
            while not seen[b]:
                seen[b] = 1
                length += 1
                b = (-2 * b) % M
            assert b == a and ell % length == 0
            if length != ell:
                continue

            # Orbit product exponent: a * (1 - (-2)**ell) / 3.
            det = (a if ell % 2 else -a) % 3
            if det not in options:
                entries = []
                odd = 1
                Q = 2**ell
                for m in range(1, N // ell + 1):
                    odd *= Q**m - ((-1)**m if ell % 2 else 1)
                    sylow = Q**(m * (m - 1) // 2)
                    step, count = (ell, m // 2) if ell % 2 else (ell // 2, m)
                    entries.append((ell*m, det*m, step, count, sylow, odd))
                options[det] = entries
            orbits.append(options[det])
        stop.append(len(orbits))

    masses = {n: defaultdict(int) for n in ranks}
    classes = {n: defaultdict(int) for n in ranks}

    def visit(first, n, det, mask, sylow, odd):
        if det == 0 and n in masses:
            quotient, remainder = divmod(odd_U[n], odd)
            assert remainder == 0
            # 3*|C|_2^2/|C|, with common denominator odd_U[n].
            masses[n][mask] += 3 * sylow * quotient
            classes[n][mask] += 1
        room = N - n
        for i in range(first, stop[room]):
            for size, t, step, count, p, o in orbits[i]:
                if size > room:
                    break
                visit(i + 1, n + size, (det + t) % 3,
                      extend_mask(mask, step, count), sylow * p, odd * o)

    visit(0, 0, 0, 1, 1, 1)
    result = {}
    for n in ranks:
        assert sum(masses[n].values()) == odd_U[n]
        assert sum(classes[n].values()) == 2**(n - 1)
        for k in range(1, n // 2 + 1):
            missing = sum(v for mask, v in masses[n].items() if not (mask >> k) & 1)
            result[n, k] = Fraction(missing, odd_U[n])
    return result, masses, classes, odd_U

first, masses, classes, odd = compute(6, [6])
order = odd[6] * 2**15 // (3 * gcd(6, 3))
print("PSU_6(2) order:", order)
for k in (2, 3):
    delta = first[6, k]
    count = order * delta
    assert count.denominator == 1
    print("n=6 k=", k, "derangements=", count, "delta=", delta, "gap=", delta - BOUND)
print("n=6 certificate: attainable dimensions | determinant-one U-classes | SU mass")
for mask, mass in sorted(masses[6].items()):
    print(tuple(k for k in range(4) if (mask >> k) & 1),
          classes[6][mask], Fraction(mass, odd[6]))

ranks = range(4, 19)
result, masses, classes, odd = compute(18, ranks)
assert all(result[key] == value for key, value in first.items())
for n, check in [(4, Fraction(19, 45)), (5, Fraction(677, 1485)),
                 (6, Fraction(4453, 10395)), (9, Fraction(8495190401, 19490780925))]:
    assert result[n, 1] == check

print("n | SU mass | exact deltas in increasing k")
for n in ranks:
    print(n, Fraction(sum(masses[n].values()), odd[n]),
          " ".join(str(result[n, k]) for k in range(1, n // 2 + 1)))
below, equal = [], []
for key, value in result.items():
    diff = 325 * value.numerator - 89 * value.denominator
    if diff < 0:
        below.append((key, str(value)))
    elif diff == 0:
        equal.append(key)
print("actions:", len(result), "below:", below, "equal:", equal)
for label, keys in [("all", list(result)), ("k>=2", [p for p in result if p[1] >= 2])]:
    least = min(result[p] for p in keys)
    print("minimum", label, [p for p in keys if result[p] == least],
          least, "gap", least - BOUND)
print("minimum for each k: k | ranks attaining minimum | delta")
for k in range(1, 10):
    vals = [(v, n) for (n, j), v in result.items() if j == k]
    least = min(v for v, n in vals)
    print(k, [n for v, n in vals if v == least], least)
```
