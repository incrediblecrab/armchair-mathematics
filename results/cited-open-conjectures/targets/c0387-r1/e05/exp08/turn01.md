```python
from itertools import product, combinations, permutations
from math import comb
from collections import Counter
import numpy as np

def patterns(total, width):
    out = []
    for mask in range(1 << width):
        rem = total - mask.bit_count()
        if rem >= 0 and rem % 2 == 0:
            out.append((mask, comb(rem // 2 + width - 1, width - 1)))
    return out

def walsh(hist):
    x = np.array(hist, dtype=np.int64)
    stride = 1
    while stride < len(x):
        y = x.reshape(-1, 2 * stride)
        lo, hi = y[:, :stride].copy(), y[:, stride:].copy()
        y[:, :stride], y[:, stride:] = lo + hi, lo - hi
        stride *= 2
    return x

# A edges: four inputs, then outputs of gates 12,34,13,124 in lane order.
# B edges: two inputs, then two outputs of gate 56.
A, B = [], []
for u in range(11):
    ha, hb = [0] * 8192, [0] * 16
    for p, cp in patterns(u, 2):
        for q, cq in patterns(u, 2):
            hb[p | (q << 2)] += cp * cq
    for a in range(u + 1):
        b = u - a
        initial = [(p | (q << 2), cp * cq)
                   for p, cp in patterns(a, 2) for q, cq in patterns(b, 2)]
        for x, z in product(range(a + 1), range(b + 1)):
            y, w = a - x, b - z
            for v in range(x + z + 1):
                middle = sum((h % 2) << j for j, h in
                             enumerate((x, y, z, w, v, x + z - v), 4))
                for end, ce in patterns(v + y + w, 3):
                    high = middle | (end << 10)
                    for inp, ci in initial:
                        ha[high | inp] += ci * ce
    A.append(walsh(ha))
    B.append(walsh(hb))
A, B = np.array(A), np.array(B)
assert [sum(int(A[u, 0]) * int(B[j-u, 0]) for u in range(j+1))
        for j in range(4)] == [1, 32, 407, 3132]
corr = np.stack([A[:2*k+1].T @ B[2*k::-1] for k in range(6)], axis=2)

def coefficients(L, d, s):
    g = []
    for i in range(s // 2 + 1):
        hi = sum((-1)**j * comb(d+1, j) * L[i-j] for j in range(i+1))
        g.append(hi - sum(comb(s-2*a, i-a)*v for a, v in enumerate(g)))
    h = [sum(v * comb(s-2*a, j-a) for a, v in enumerate(g) if a <= j <= s-a)
         for j in range(s+1)]
    for k, count in enumerate(L):
        assert count == sum(h[j]*comb(k-j+d, d) for j in range(min(k,s)+1))
    return tuple(g)

for r in (1, 2, 3):
    freq, low, high, best, hits = Counter(), None, None, None, []
    for aa in combinations(range(13), r):
        for bb in permutations(range(4), r):
            masks = [(0, 0)]
            for a, b in zip(aa, bb):
                masks += [(p | (1 << a), q | (1 << b)) for p, q in masks]
            sums = sum(corr[p, q] for p, q in masks)
            assert not np.any(sums % (1 << r))
            L = tuple(map(int, sums >> r))
            g = coefficients(L, 11, 9)
            freq[g] += 1
            low = g if low is None else tuple(map(min, zip(low, g)))
            high = g if high is None else tuple(map(max, zip(high, g)))
            row = (g[-1], g, aa, bb, L)
            if best is None or row < best:
                best = row
            if min(g) < 0 and len(hits) < 5:
                hits.append(row)
    print("pairs, cases, profiles, coordinate extrema:", r, freq.total(), len(freq), low, high)
    print("smallest top (top, gamma, A edges, paired B edges, L[0:6]):", best)
    print("negative cases:", sum(c for g,c in freq.items() if min(g)<0), hits)
```
