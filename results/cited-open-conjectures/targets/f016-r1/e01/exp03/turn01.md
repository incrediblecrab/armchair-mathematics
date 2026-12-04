```python
from collections import Counter
from functools import cache
from math import comb
import numpy as np

@cache
def identity(u, cap):
    # First three columns each sum to u. After j columns, (a,b)
    # determines the third row's used capacity as j*u-a-b.
    assert comb(u + 2, 2)**3 < 2**63
    n = cap + 1
    dp = np.zeros((n, n), dtype=np.int64)
    dp[0, 0] = 1
    a, b = np.ogrid[:n, :n]
    for j in (1, 2, 3):
        nxt = np.zeros_like(dp)
        for x in range(min(u, cap) + 1):
            for y in range(min(u - x, cap) + 1):
                nxt[x:, y:] += dp[:n-x, :n-y]
        nxt[j*u - a - b > cap] = 0
        dp = nxt
    return int(dp.sum())  # The fourth column is forced.

def newton(samples):
    diffs = []
    while samples:
        diffs.append(samples[0])
        samples = [y-x for x, y in zip(samples, samples[1:])]
    return lambda m: sum(c * comb(m, i) for i, c in enumerate(diffs) if i <= m)

def column_fixed(u, cap):
    h = cap // 3
    return sum(max(0, min(h, u-x) - max(0, u-x-h) + 1)
               for x in range(min(h, u) + 1))

def product(*factors):
    p = [1]
    for f in factors:
        out = [0] * (len(p) + len(f) - 1)
        for i, v in enumerate(p):
            for j, w in enumerate(f):
                out[i+j] += v*w
        p = out
    return p

one_minus_z = [1, -1]
other_det = product(one_minus_z, [1, 0, 0, -1], [1, 0, 0, -1])
dets = [product(*([one_minus_z]*7)),
        product(one_minus_z, *([[1, 1, 1]]*3)),
        other_det, other_det, other_det]

names = ("trivial", "row", "column", "diagonal+", "diagonal-")
signs = Counter()
row_min = [None]*21
examples = []
negative = []
for s in range(1, 6):
    for R in range(s+1, 3*s):
        E = newton([identity(m*s, m*R) for m in range(7)])
        assert E(7) == identity(7*s, 7*R)
        fixed = []
        for m in range(28):
            u, cap = m*s, m*R
            d = comb(u+2, 2)
            fixed.append((E(m), int(u % 3 == 0), column_fixed(u, cap), d, d))

        for k in range(28):
            A = tuple(sum(c * fixed[k-3*j][i] for j, c in enumerate(p) if 3*j <= k)
                      for i, p in enumerate(dets))
            if k > 20:
                assert A == (0, 0, 0, 0, 0), (s, R, k, A)
                continue
            e, *lines = A
            S = sum(lines)
            nums = [e+2*S] + [e+3*a-S for a in lines]
            assert all(v % 9 == 0 for v in nums), (s, R, k, A, nums)
            mult = tuple(v//9 for v in nums)
            assert mult[0] + 2*sum(mult[1:]) == e
            for i, v in enumerate(mult):
                signs[(v > 0) - (v < 0)] += 1 if i == 0 else 2
                if v < 0:
                    negative.append((s, R, k, names[i], A, v))
            entry = (mult[1], s, R)
            if row_min[k] is None or entry < row_min[k]:
                row_min[k] = entry
            if (s, R) == (1, 2) and k in (1, 4, 10, 17, 18):
                examples.append((s, R, k, A, mult))

print("individual multiplicities by sign:", dict(sorted(signs.items())))
print("minimum row-kernel multiplicity at k=0,...,20:", [v[0] for v in row_min])
print("minimizing margins in the same order:", [v[1:] for v in row_min])
print("samples (s,R,k; traces e,row,col,diag+,diag-; multiplicities trivial then kernels):")
for entry in examples:
    print(entry)
print("negative certificates:", negative)
```
