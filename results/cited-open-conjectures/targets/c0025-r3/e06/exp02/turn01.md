```python
from collections import Counter
from fractions import Fraction
from math import prod

targets = (8, 10, 12)
N = max(targets)

def remainder(f, h):
    while f.bit_length() >= h.bit_length():
        f ^= h << (f.bit_length() - h.bit_length())
    return f

# Bit i is the coefficient of t^i. Exclude t because the matrix is invertible.
irreducibles = []
for d in range(1, N + 1):
    divisors = [h for e, h in irreducibles if 2 * e <= d]
    for f in range((1 << d) + 1, 1 << (d + 1), 2):
        if all(remainder(f, h) for h in divisors):
            irreducibles.append((d, f))

def partitions(n, cap):
    if n == 0:
        yield ()
    for j in range(1, min(n, cap) + 1):
        for tail in partitions(n - j, j):
            yield (j,) + tail

# Mask: bit 0 = conjugate into GL_m(4); bit 1 = conjugate into its Frobenius coset.
primary = {}
for d in range(1, N + 1):
    q = 1 << d
    primary[d] = []
    for k in range(1, N // d + 1):
        for p in partitions(k, k):
            a = Counter(p)
            col_sq = sum(sum(j >= i for j in p) ** 2 for i in range(1, p[0] + 1))
            exp = col_sq - sum(b * (b + 1) // 2 for b in a.values())
            centralizer = q**exp * prod(q**i - 1 for b in a.values()
                                        for i in range(1, b + 1))
            linear = d % 2 == 0 or all(b % 2 == 0 for b in a.values())
            frobenius = all(j % 2 == 0 for j in p)
            primary[d].append((d * k, centralizer, int(linear) + 2 * int(frobenius)))

def gl(n, q):
    return prod(q**n - q**i for i in range(n))

orders = {n: gl(n, 2) for n in targets}
elements = {n: [0] * 4 for n in targets}
classes = {n: [0] * 4 for n in targets}

def enumerate_types(start, dim, centralizer, mask):
    if dim in orders:
        size, rem = divmod(orders[dim], centralizer)
        assert rem == 0
        elements[dim][mask] += size
        classes[dim][mask] += 1
    for i in range(start, len(irreducibles)):
        d, _ = irreducibles[i]
        if dim + d > N:
            break
        for weight, factor, local_mask in primary[d]:
            if dim + weight > N:
                break
            enumerate_types(i + 1, dim + weight, centralizer * factor, mask & local_mask)

enumerate_types(0, 0, 1, 3)
threshold = Fraction(89, 325)
print("Column order: linear only, Frobenius only, both, neither")
for n in targets:
    m = n // 2
    assert sum(elements[n]) == orders[n]
    masses = [Fraction(elements[n][i], orders[n]) for i in (1, 2, 3, 0)]
    print(f"m={m}, coset degree={orders[n] // (2 * gl(m, 4))}")
    print("  classes:", *(classes[n][i] for i in (1, 2, 3, 0)))
    print("  masses:", *masses)
    print("  sum:", sum(masses), "delta minus 89/325:", masses[-1] - threshold)
    print("  delta:", format(float(masses[-1]), ".9f"),
          "Frobenius-only:", format(float(masses[1]), ".9f"))
```
