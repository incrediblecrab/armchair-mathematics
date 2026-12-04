```python
from collections import Counter
from itertools import combinations_with_replacement
from math import comb
import numpy as np

M = 4096
lowbits = 0x555
def plus(x, y):
    return x ^ y ^ ((x & y & lowbits) << 1)
def neg(x):
    return x ^ ((x & lowbits) << 1)
def weight(x):
    return sum((x >> (2*i)) & 3 for i in range(6)) % 4

E = [4**i for i in range(6)]
c = sum(E)
def seed_layers(reps):
    a = np.zeros((33, M), dtype=np.int64)
    a[0, 0] = 1
    ix = np.arange(M)
    for x, m in zip(reps, (3, 3, 3, 3, 2, 2)):
        for y in (x, c-x):
            for _ in range(m):
                a[1:] += a[:-1][:, plus(ix, neg(y))]
    assert [int(r.sum()) for r in a] == [comb(32, j) for j in range(33)]
    assert a[32, 0] == 1 and a[28, 0] == 0
    return a

# For added terms U and a j-term subsum y, the 28-zero obstruction is
# y in Sigma_(4+j)(seed); the 24-target obstruction is y-t in Sigma_(8+j).
a = seed_layers([0] + E[:5])
holes = [set(map(int, np.flatnonzero(r == 0))) for r in a]
counts = [Counter() for _ in range(14)]
best = [None] * 14
def grow(t, U, layers, total, allowed):
    n = len(U)
    counts[n][U] += 1
    if best[n] is None:
        best[n] = (U, t)
    if n == 13:
        return
    # Every candidate has to work with the subset consisting of all of U.
    for z in allowed[n+1]:
        x = plus(z, neg(total))
        if U and x < U[-1]:
            continue
        moved = []
        for j, row in enumerate(layers, 1):
            new = {plus(v, x) for v in row}
            if not new <= allowed[j]:
                break
            moved.append(new)
        else:
            nxt = [layers[0]] + [layers[i] | moved[i-1] for i in range(1, n+1)] + [moved[-1]]
            grow(t, U+(x,), nxt, z, allowed)

for t in sorted(holes[8]):
    allowed = [holes[4+j] & {plus(t,v) for v in holes[8+j]} for j in range(14)]
    assert 0 in allowed[0]
    grow(t, (), [{0}], 0, allowed)
print("Affine frame: length, distinct surviving extension multisets, (extension,target) pairs, min/max holes")
for n, b in enumerate(counts):
    print(32+n, len(b), sum(b.values()), (min(b.values()), max(b.values())) if b else None)
last = max(i for i, b in enumerate(counts) if b)
U, t = best[last]
print("deepest affine example (base-4 packing coordinate 1 least significant):", U, t)
b = np.zeros((33+last, M), dtype=np.int64)
b[:33] = a
for x in U:
    b[1:] += b[:-1][:, plus(np.arange(M), neg(x))]
assert b[28, 0] == b[24, t] == 0
print("direct DP at deepest example: N28, N24(t), holes24, N24 total:",
      int(b[28, 0]), int(b[24, t]), int(np.count_nonzero(b[24] == 0)), int(b[24].sum()), flush=True)

a = seed_layers(E)
w = np.array([weight(x) for x in range(M)])
# A nonempty subset of additions of size j makes a 28-zero iff its
# weight minus j is 0 mod 4. A 24-target is hit iff its weight is an
# attainable subset sum of these deviations (including the empty subset).
for j in range(1, 14):
    assert np.array_equal(a[4+j] > 0, w == (4+j)%4)
for j in range(14):
    assert np.array_equal(a[8+j] > 0, w == (8+j)%4)
for n in range(14):
    multisets = pairs = 0
    types = []
    for ds in combinations_with_replacement(range(4), n):
        sums = {0}
        for d in ds:
            fresh = {(x+d)%4 for x in sums}
            if 0 in fresh:
                break
            sums |= fresh
        else:
            if len(sums) == 4:
                continue
            ways = 1
            for m in Counter(ds).values():
                ways *= comb(1024+m-1, m)
            multisets += ways
            pairs += ways * (4-len(sums)) * 1024
            types.append(ds)
    print("unit", 32+n, multisets, pairs, types)
    if not multisets:
        break
```
