```python
from itertools import combinations
from functools import reduce
from operator import xor
from math import comb
import numpy as np

def supports(d):
    frame = (0,) + tuple(1 << i for i in range(d))
    pool = sorted(set(range(1 << d)) - set(frame))
    for prefix in combinations(pool, 11 - len(frame)):
        last = reduce(xor, frame + prefix, 0)
        if last > prefix[-1] and last not in frame:
            yield frame + prefix + (last,)

def subsets(k):
    return np.array(list(combinations(range(12), k)), dtype=np.intp)

six, eight = subsets(6), subsets(8)
eight_masks = (1 << eight).sum(axis=1)
# Never take a pair at the distinguished double, even when it would be legal.
eligible = np.array([np.flatnonzero((six != j).all(axis=1)) for j in range(12)])
parity = np.array([x.bit_count() % 2 for x in range(4096)], dtype=np.uint8)
upper_patterns = np.arange(4096)[:, None]

def indexed_N20(A, B, double):
    dp = np.zeros((21,) + (4,) * 5, dtype=np.int64)
    dp[(0,) * 6] = 1
    for i, (a, b) in enumerate(zip(A, B)):
        g = tuple(((a >> t) & 1) + 2 * ((b >> t) & 1) for t in range(5))
        for _ in range(2 if i == double else 3):
            dp[1:] += np.roll(dp[:-1], g, axis=(1, 2, 3, 4, 5))
    assert int(dp[20].sum()) == comb(35, 20)
    return int(dp[(20,) + (0,) * 5])

# Twelve distinct residues have affine dimension 4 or 5. An affine frame
# can be normalized in either case; its coordinate change lifts modulo 4.
for d in (5, 4):
    size = 1 << d
    offsets = (size * np.arange(12))[:, None]
    tested = unexcluded = 0
    min_six, min_octets, worst = 1000, 1000, None

    for A in supports(d):
        tested += 1
        a = np.array(A)
        V = eight_masks[np.bitwise_xor.reduce(a[eight], axis=1) == 0]

        # A parity octet V leaves exactly six pairs to take. For any lifts,
        # their required XOR is the negative divided sum of the eight singles.
        # Count all six-subsets for EACH target, not merely their linear span.
        h = np.bitwise_xor.reduce(a[six], axis=1)
        counts = np.bincount((h[eligible] + offsets).ravel(),
                             minlength=12 * size).reshape(12, size)
        least = counts.min(axis=1)

        if d == 5:
            n_good, fifth = len(V), 0
        else:
            # The six pairs cannot change coordinate five. Exhaust its upper
            # bits: an octet is usable exactly when their parity on V is zero.
            good = (parity[upper_patterns & V] == 0).sum(axis=1)
            fifth = int(good.argmin())
            n_good = int(good[fifth])

        # Each (octet, six-subset) gives a distinct multiplicity vector.
        # It gives at least six indexed choices: for t = |octet intersect six|
        # and z = 1 if the double is in the octet, the weight is
        # 2**z * 3**(14 - 2*t - z), with t <= 6.
        bounds = 6 * n_good * least
        unexcluded += int(np.count_nonzero(bounds == 0))
        min_six = min(min_six, int(least.min()))
        min_octets = min(min_octets, n_good)
        j = int(bounds.argmin())
        record = (int(bounds[j]), A, j, fifth)
        if worst is None or record < worst:
            worst = record

    bound, A, j, fifth = worst
    B = tuple((0 if i <= d else (7*i*i + 11*i + 5) % size)
              | ((((fifth >> i) & 1) << 4) if d == 4 else 0)
              for i in range(12))
    n = indexed_N20(A, B, j)
    assert n >= bound
    print(f"d={d}: normalized supports={tested}, marked placements={12*tested}, "
          f"unexcluded={unexcluded}, min six-subsets per XOR target={min_six}, "
          f"min usable octets={min_octets}, uniform indexed N20 bound={bound}")
    print(f"  independent indexed DP: a={A}, b={B}, double index={j} "
          f"(zero-based), N20={n}")
```
