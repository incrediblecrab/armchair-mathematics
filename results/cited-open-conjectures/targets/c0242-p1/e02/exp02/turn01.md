```python
from bisect import bisect_left
from itertools import product
from math import comb, gcd, isqrt, prod

def window_sums(n, jumps):
    F = [bisect_left(jumps, k) % 2 for k in range(n + 1)]
    N = n - 3
    sums = [0] * 4
    c = 1
    for j in range(N + 1):
        w = -c if j % 2 else c
        for t in range(4):
            sums[t] += w * F[t + j]
        c = c * (N - j) // (j + 1)
    return tuple(sums)

gaps = range(2, 129, 2)
totals = [0] * 4
print("n | gap tuples | admissible translations across tuples | survivors W1=...=Wi for i=2,3,4,5")

for h in range(8):
    n = 8194 + 30 * h
    M = n - 1
    counts = [0] * 4
    tested = translations = 0
    example = None

    # Independent exhaustive index of the first binomial ratio; it is strictly decreasing.
    ratio_index = {}
    for x in range(M - 1):
        u, v = (M - x) * (M - x - 1), (x + 1) * (x + 2)
        d = gcd(u, v)
        ratio_index[u // d, v // d] = x
    assert len(ratio_index) == M - 1

    for a, b, c in product(gaps, repeat=3):
        offsets = (0, 2, 2 + a, 2 + a + b, 2 + a + b + c)
        s, t, z = offsets[2:]
        P1 = 2 * s * t * z
        P2 = 2 * (s - 2) * (t - 2) * (z - 2)
        d = gcd(P1, P2)
        p, q = P1 // d, P2 // d
        tested += 1
        translations += M - z + 1

        # p(x+1)(x+2) - q(M-x)(M-x-1) = A*x^2 + B*x + C.
        A, B, C = p - q, 3 * p + (2 * M - 1) * q, 2 * p - M * (M - 1) * q
        assert A > 0 and B > 0 and C < 0
        disc = B * B - 4 * A * C
        r = isqrt(disc)
        x = None
        if r * r == disc:
            k, rem = divmod(r - B, 2 * A)
            if rem == 0 and 0 <= k <= M - 2:
                x = k
        assert x == ratio_index.get((p, q))
        if x is None or x + z > M:
            continue

        jumps = tuple(x + j for j in offsets)
        target = comb(M, x) * P1
        assert target == comb(M, x + 2) * P2
        counts[0] += 1
        for i in range(2, 5):
            k = jumps[i]
            Pi = prod(abs(k - j) for j in jumps if j != k)
            Wi = comb(M, k) * Pi
            if Wi != target:
                if example is None:
                    d = gcd(Wi, target)
                    example = (jumps, i + 1, Wi // d, target // d)
                break
            counts[i - 1] += 1
        else:
            sums = window_sums(n, jumps)
            print("HIT: n, jumps (toggle at b_i+1), four windows:", n, jumps, sums)
            assert sums == (0, 0, 0, 0)

    assert tested == 64**3
    print(n, tested, translations, counts)
    if example is not None:
        print("  rejection example (jumps, i, reduced numerator and denominator of Wi/W1):", example)
    totals = [u + v for u, v in zip(totals, counts)]

print("Total successive survivors:", totals)
```
