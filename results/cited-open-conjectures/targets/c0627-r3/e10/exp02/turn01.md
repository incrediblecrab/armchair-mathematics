```python
from itertools import combinations
from math import comb
import numpy as np

# Enumerate every four-XOR-free support containing 0. A new point is
# admissible iff none of its new pair directions is already present.
through_zero = [0] * 33
example = {}

def extend(S, directions):
    h = len(S)
    through_zero[h] += 1
    example.setdefault(h, S)
    for x in range(S[-1] + 1, 32):
        new = sum(1 << (x ^ y) for y in S)
        if not (directions & new):
            extend(S + (x,), directions | new)

extend((0,), 0)
supports = [1] + [32 * through_zero[h] // h for h in range(1, 33)]
assert all(h * supports[h] == 32 * through_zero[h] for h in range(1, 33))
print("four-XOR-free supports by size:", [(h, n) for h, n in enumerate(supports) if n])

# Without an indexed zero four, at most one site can repeat, and its
# multiplicity is at most three. These three cases are disjoint.
def free_multisets(n):
    return supports[n] + (n - 1) * supports[n - 1] + (n - 2) * supports[n - 2]

print("four-XOR-free multisets at lengths 8,9,10:",
      [free_multisets(n) for n in (8, 9, 10)])
assert supports[8] == free_multisets(10) == 0
nine = example[7] + (0, 0)
print("sharp length-nine control:", nine, "indexed N4:",
      sum((a ^ b ^ c ^ d) == 0 for a, b, c, d in combinations(nine, 4)))

# For each singleton count in the low-pair branch, compute the exact
# worst-case maximum number of disjoint pairs in one parity direction.
matching = {}
for h in (25, 27, 29, 31):
    O = set(range(32)) - set(example[32 - h])
    counts = [sum((x ^ d) in O for x in O) // 2 for d in range(1, 32)]
    lower = (comb(h, 2) + 30) // 31
    assert sum(counts) == comb(h, 2) and max(counts) == lower
    matching[h] = lower
print("singleton count -> sharp guaranteed parallel pairs:", matching)

for L, cutoff in ((39, 8), (43, 10)):
    low, high = [], []
    for m in range(L // 2 + 1):
        h = L - 2 * m
        if h > 32:
            continue
        if m < cutoff:
            assert matching[h] >= 10
            low.append((m, h))
        else:
            high.append(m)
    print("length", L, "low (pairs,singletons):", low,
          "high pair range:", (min(high), max(high)))

# Check the parallel-pair carry identity in each coordinate for every
# possible direction bit, choice of its lift, and four binary labels.
for delta in range(4):
    for mask in range(16):
        total = sum(delta + 2 * ((mask >> i) & 1) for i in range(4))
        assert (total % 4 == 0) == (mask.bit_count() % 2 == 0)

print("marked-group Davenport thresholds:",
      {h: 1 + 5 * (4 - 1) + (h - 1) for h in (16, 32)})
print("completion (length, removed zero, remainder, needed zero):",
      [(L, z, L-z, L-15-z) for L, zs in ((39, (4, 8)), (43, (8,))) for z in zs])

# Unrestricted indexed group-ring coefficient on the sharp lower controls:
# z zeros and three copies of each standard basis vector in C_4^5.
def control(z, target):
    dp = np.zeros((target + 1,) + (4,) * 5, dtype=np.int64)
    dp[(0,) * 6] = 1
    for _ in range(z):
        dp[1:] = dp[1:] + dp[:-1]
    for axis in range(1, 6):
        for _ in range(3):
            dp[1:] = dp[1:] + np.roll(dp[:-1], 1, axis=axis)
    return int(dp[(target,) + (0,) * 5])

for t in (24, 28):
    values = [control(t - 1, t), control(t, t)]
    assert values == [0, 1]
    print("target", t, "indexed coefficients at lengths", (t + 14, t + 15), ":", values)
```
