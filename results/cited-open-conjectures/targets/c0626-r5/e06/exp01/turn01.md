```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from functools import reduce
from operator import xor
from shutil import which
import numpy as np

def spanmap(a, b, c):
    return (0, a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)

GL = [spanmap(a, b, c) for a, b, c in permutations(range(1, 8), 3) if a ^ b != c]
def dot(w, x):
    return (w & x).bit_count() & 1

bits = np.array([[(z >> j) & 1 for j in range(5)] for z in range(32)], dtype=np.int16)
h = np.arange(32768, dtype=np.int32)
hs = [h & 31, (h >> 5) & 31, h >> 10]
X = np.array([reduce(xor, (hs[i] for i in range(3) if m >> i & 1), np.zeros_like(h))
              for m in range(8)])

seen = set()
rows = []
total = np.zeros(4, dtype=np.int64)
for C in combinations_with_replacement(range(8), 9):
    # Rows of a generator of the 3-dimensional affine dependence code.
    # All words must be even; weight two would mean coincident labels.
    if C in seen or reduce(xor, C) or min(sum(dot(w, c) for c in C) for w in range(1, 8)) < 4:
        continue
    orbit = [tuple(sorted(g[c] for c in C)) for g in GL]
    seen.update(orbit)
    stab = [g for g, u in zip(GL, orbit) if u == C]
    cnt = Counter(C)
    singles = [a for a in cnt if a == min(g[a] for g in stab)]
    pairs = [(a, b) for a, b in product(cnt, repeat=2)
             if (a != b or cnt[a] >= 2) and (a, b) == min((g[a], g[b]) for g in stab)]

    F = next(f for f in combinations(range(9), 3) if len(set(f)) == 3 and
             len(set(spanmap(*(C[i] for i in f)))) == 8)
    B = tuple(i for i in range(9) if i not in F)
    order = B + F
    P = []
    for j in range(3):
        w = next(w for w in range(1, 8) if tuple(dot(w, C[i]) for i in F)
                 == tuple(int(j == k) for k in range(3)))
        P.append(sum(dot(w, C[i]) << k for k, i in enumerate(B[1:])))
    assert len(set((0, 1, 2, 4, 8, 16, *P))) == 9

    # For each parity mask of free counts, and each XOR of middle bits,
    # retain exactly those marks where reducing capacity 3 to 2 blocks
    # every solution found. A zero sum is blocked iff it uses 3 at the mark.
    allowed = np.full((8, 32), 511, dtype=np.uint16)
    for y in product(range(4), repeat=3):
        m = sum((v & 1) << i for i, v in enumerate(y))
        b = (-np.array(y) @ bits[P] - 2*bits) % 4
        s = b.sum(axis=1) + sum(y)
        b0 = (-s) % 4
        good = np.isin(s + b0, (4, 20))
        used3 = ((b0 == 3).astype(int) + (b == 3) @ (1 << np.arange(1, 6))
                 + sum((v == 3) << (6+i) for i, v in enumerate(y)))
        allowed[m, good] &= used3[good].astype(np.uint16)
    surviving_marks = np.bitwise_and.reduce(allowed[np.arange(8)[:, None], X], axis=0)
    def nmid(a):
        return int(np.count_nonzero(surviving_marks & (1 << order.index(C.index(a)))))
    stats = (len(singles), len(pairs), sum(map(nmid, singles)), sum(nmid(a) for a, b in pairs))
    total += stats
    rows.append((C, F, P, stats))
    print(len(rows)-1, ''.join(map(str, C)), 'extra parities', *P,
          'orbits(4;5,6), mod4 survivors(4;5,6):', *stats)
print('TOTAL unmarked, marked(4), marked(5,6), mod4 survivors(4), mod4 survivors(5,6):',
      len(rows), *total)
print('native compiler for the mod8 screen:', which('c++') or which('g++') or which('clang++'))
```
