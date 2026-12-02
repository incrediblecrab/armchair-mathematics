```python
from collections import Counter
from fractions import Fraction
from math import comb, factorial

N = 51
P = [[1]]
# A partition has beads at lambda_i + N - i, for i = 1,...,N.
# Moving one bead up to an empty adjacent position adds one corner.
level = {(1 << N) - 1: 1}
for s in range(1, N + 1):
    nxt = {}
    for shape, f in level.items():
        movable = shape & ~(shape >> 1)
        while movable:
            bead = movable & -movable
            movable ^= bead
            child = shape + bead
            nxt[child] = nxt.get(child, 0) + f
    level = nxt
    row = [0] * (s + 1)
    for shape, f in level.items():
        row[shape.bit_length() - N] += f * f
    assert sum(row) == factorial(s)
    assert sum(row[1:3]) == comb(2 * s, s) // (s + 1)
    assert row[1] == row[s] == 1
    P.append(row)
assert P[8] == [0, 1, 1429, 14337, 17557, 6105, 841, 49, 1]
del level, nxt

def product(r, s):
    out = [0] * (r + s + 1)
    for i, a in enumerate(P[r][1:], 1):
        for j, b in enumerate(P[s][1:], 1):
            out[i + j] += a * b
    return out

pairs = ties = 0
signs = Counter()
zero_locations = Counter()
negative = []
shoulder = []
below_mass_ratio = Counter()
for n in range(18, 51):
    for m in range(3, n):
        pairs += 1
        A = product(m - 1, n + 1)
        B = product(m, n)
        mode = B.index(max(B))
        ties += B.count(B[mode]) > 1
        for d in range(2, m + n + 1):
            a, b = A[d], B[d]
            sign = (a > b) - (a < b)
            signs[sign] += 1
            if sign == 0:
                zero_locations["bottom" if d == 2 else "top" if d == m+n else "interior"] += 1
            if sign < 0:
                negative.append((m, n, d, a, b))
        assert mode + 6 <= m + n
        for h in range(1, 7):
            d = mode + h
            shoulder.append((Fraction(A[d], B[d]), m, n, mode, d, A[d], B[d]))
            below_mass_ratio[h] += m * A[d] < (n + 1) * B[d]

shoulder.sort()
print("pairs, supported degrees, shoulder degrees, tied modes:",
      pairs, sum(signs.values()), len(shoulder), ties)
print("sign counts:", dict(signs), "equality locations:", dict(zero_locations))
print("first negative certificates (m,n,d,A,B):", negative[:3])
print("smallest shoulder ratio (ratio,m,n,mode,d,A,B):", shoulder[0])
print("six lowest shoulder entries, in exact ratio order (m,n,mode,d):",
      [entry[1:5] for entry in shoulder[:6]])
print("offset | minimizing (m,n,d) | floor(10^9 * min ratio) | count below total-mass ratio")
for h in range(1, 7):
    ratio, m, n, mode, d, a, b = next(e for e in shoulder if e[4] - e[3] == h)
    print(h, (m, n, d), (10**9 * ratio.numerator) // ratio.denominator, below_mass_ratio[h])
```
