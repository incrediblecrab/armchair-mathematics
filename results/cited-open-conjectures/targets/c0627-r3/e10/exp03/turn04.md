```python
from itertools import combinations
from collections import Counter
import numpy as np

I = np.arange(4096, dtype=np.int32)
def add(x, y):
    return x ^ y ^ ((x & y & 0x555) << 1)
def neg(x):
    return x ^ ((x & 0x555) << 1)

E = [4**i for i in range(6)]
c = sum(E)
a = np.zeros((33, 4096), dtype=bool)
a[0, 0] = True
for g, m in zip([0]+E[:5], [3,3,3,3,2,2]):
    for v in (g, c-g):
        for _ in range(m):
            a[1:] |= a[:-1][:, add(I, neg(v))]
holes = [np.flatnonzero(~row) for row in a]

# Enumerate exactly the kernels realizable by five distinct nonzero Boolean
# columns in five coordinates. Row order, repetitions, and zero rows do not
# affect either the kernel or the distinct/nonzero-column test.
P = list(combinations(range(6), 2))  # column index 5 denotes the zero column
dist = {}
ann = {}
for r in range(1,32):
    dist[r] = sum(1 << j for j,(u,v) in enumerate(P)
                  if ((r >> u) ^ (r >> v)) & 1)
    dots = sum((I[:1024] >> (2*i)) & 3 for i in range(5) if r >> i & 1)
    ann[r] = int.from_bytes(np.packbits(dots % 4 == 0, bitorder="little").tobytes(), "little")
kernels = {}
allsep = (1 << len(P))-1
for d in range(3,6):
    for rows in combinations(range(1,32), d):
        sep, K = 0, (1 << 1024)-1
        for r in rows:
            sep |= dist[r]
            K &= ann[r]
        if sep == allsep:
            kernels.setdefault(K, rows)
print("realizable kernels by order:", sorted(Counter(K.bit_count() for K in kernels).items()), flush=True)

def bad_layer(K, h):
    # A missing image point is equivalent to an entire missing kernel coset.
    if len(h) < len(K):
        return False
    missing = np.zeros(4096, dtype=bool)
    missing[h] = True
    v = h
    for k in K[1:]:
        v = v[missing[add(v,k)]]
        if len(v) < len(K):
            return False
    return True

profiles = Counter()
worst = []
for bits, rows in kernels.items():
    K = np.flatnonzero(np.unpackbits(np.frombuffer(bits.to_bytes(128,"little"),
                                                   dtype=np.uint8), bitorder="little"))
    if len(K) == 1:
        continue
    e = 4 if np.any(add(K,K)) else 2
    D = {(2,2):2,(4,2):3,(4,4):4,(8,4):5,(16,4):7}[len(K),e]
    bad = {k for k in range(4,22) if bad_layer(K, holes[k])}
    assert 4 in bad
    # A longest quotient-zero subsequence among n additions has
    # n+1-D <= j <= n. A full projected (4+j)-layer forces a zero 28.
    cutoff = next(n for n in range(1,14)
                  if all(4+j not in bad for j in range(max(0,n+1-D),n+1)))
    profiles[len(K),e,cutoff,tuple(sorted(bad))] += 1
    worst.append((cutoff,rows,tuple(map(int,K)),sorted(bad)))
print("order, exponent, sufficient #additions for zero 28 alone, incomplete seed layers (4..21), kernels")
for profile,n in sorted(profiles.items()):
    print(*profile,n)
print("worst zero-28-only cutoff and one reproducer:", max(worst), flush=True)
```
