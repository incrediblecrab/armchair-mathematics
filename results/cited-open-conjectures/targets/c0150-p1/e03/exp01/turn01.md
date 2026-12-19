```python
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS",
             "VECLIB_MAXIMUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

import hashlib
import math
import tempfile
from contextlib import ExitStack
from functools import cache
from itertools import combinations
import numpy as np

try:
    from threadpoolctl import threadpool_limits
except ImportError:
    pass
else:
    threadpool_limits(limits=1, user_api="blas")

p = (1 << 61) - 1
v = [0] + [pow(1 - (1 << k), -1, p) for k in range(1, 27)]
assert all((1 - (1 << k)) * v[k] % p == 1 for k in range(1, 27))

# a[i-1] is the coefficient of z^i; the constant coefficient is zero.
def assemble(parts, mod, weights):
    a = [1]
    for b, f in parts:
        h = [x * f for x in a] + [0] * len(b)
        for i, x in enumerate(a):
            for j, y in enumerate(b, 1):
                h[i + j] -= x * y
        a = [x % mod for x in h]
    return a, sum(x * weights[i] for i, x in enumerate(a, 1)) % mod

def join(left, right, mod, weights):
    a, f = left
    b, g = right
    return (f*g - sum(x*y*weights[i+j]
                      for i, x in enumerate(a, 1)
                      for j, y in enumerate(b, 1))) % mod

children, size, data, ids = [], [], [], {}
def forests(rem, lo, stop):
    if not rem:
        yield ()
        return
    for t in range(lo, stop):
        if size[t] > rem:
            break
        for tail in forests(rem - size[t], t, stop):
            yield (t,) + tail

counts = [0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486]
for r in range(1, 14):
    start = len(children)
    for ch in forests(r - 1, 0, start):
        children.append(ch)
        size.append(r)
        data.append(assemble((data[t] for t in ch), p, v))
    ids[r] = range(start, len(children))
    assert len(ids[r]) == counts[r]
    assert len(set(children[start:])) == counts[r]

def edges(pair):
    e = []
    labels = iter(range(sum(size[t] for t in pair)))
    def visit(t):
        root = next(labels)
        for c in children[t]:
            e.append((root, visit(c)))
        return root
    a, b = map(visit, pair)
    e.append((a, b))
    return sorted(e)

def verify_ties(r, groups):
    n = 2*r
    d = n*(n-1)//2
    # Inclusion-exclusion gives deg(D_n F) <= d. Through degree d,
    # |[q^i]D_n F| <= 2^n times the unrestricted coloring count at d.
    bound = (1 << n) * math.comb(d+n-1, n-1)
    bits = (2*bound).bit_length()
    base = 1 << bits
    mod = 1 << (bits*(d+1))
    w = [0] + [pow(1-base**k, -1, mod) for k in range(1, n+1)]
    D = math.prod(1-base**k for k in range(1, n+1)) % mod
    D2 = math.prod(1-(1 << k) for k in range(1, n+1)) % p

    @cache
    def rooted(t):
        return assemble((rooted(c) for c in children[t]), mod, w)

    def coefficients(pair, fp):
        packed = D * join(rooted(pair[0]), rooted(pair[1]), mod, w) % mod
        poly = []
        for _ in range(d+1):
            c = packed & (base-1)
            if c >= base//2:
                c -= base
            assert abs(c) <= bound
            poly.append(c)
            packed = (packed-c) >> bits
        assert sum(poly) == math.factorial(n)
        assert sum(c << i for i, c in enumerate(poly)) % p == D2*fp % p
        return poly

    for fp, pairs in sorted(groups.items()):
        assert len(pairs) == len(set(pairs)) >= 2
        polys = {pair: coefficients(pair, fp) for pair in pairs}
        for a, b in combinations(pairs, 2):
            print("TIED TREES", n, fp, edges(a), edges(b))
            k = next((i for i in range(d+1) if polys[a][i] != polys[b][i]), None)
            if k is None:
                print("COUNTEREXAMPLE: common D_n F coefficients, constant first:", polys[a])
            else:
                print("EXACTLY DISTINCT: first differing degree and coefficients:",
                      k, polys[a][k], polys[b][k])

def run(r):
    types = ids[r]
    R = len(types)
    M = [[(v[i]*v[j]-v[i+j]) % p for j in range(1, r+1)]
         for i in range(1, r+1)]
    A = [data[t][0] for t in types]
    B = [[sum(x*y for x, y in zip(row, a)) % p for row in M] for a in A]
    block = 192
    mask = (1 << 21)-1

    def pack(rows):
        x = np.asarray(rows, dtype=np.uint64)
        return np.concatenate([((x >> s) & mask).astype(np.float64)
                               for s in (0, 21, 42)])

    aa = [pack(A[i:i+block]) for i in range(0, R, block)]
    bb = [pack(B[i:i+block]) for i in range(0, R, block)]

    def tiles():
        for u, left in enumerate(aa):
            h = left.shape[0]//3
            for t in range(u, len(bb)):
                right = bb[t]
                w = right.shape[0]//3
                # All limb products and sums are exact integers in binary64:
                # even a sum of three limb dot products is < 3*13*2^42.
                z = (left @ right.T).reshape(3, h, 3, w)
                acc = np.zeros((h, w), dtype=np.uint64)
                for k in range(5):
                    lo, hi = max(0, k-2), min(2, k)
                    c = z[lo, :, k-lo, :].copy()
                    for i in range(lo+1, hi+1):
                        c += z[i, :, k-i, :]
                    x = c.astype(np.uint64)
                    s = (21*k) % 61
                    if s:
                        x = ((x & ((1 << (61-s))-1)) << s) + (x >> (61-s))
                    acc += x
                acc = (acc & p) + (acc >> 61)
                acc = np.where(acc >= p, acc-p, acc)
                i, j = u*block, t*block
                for di, dj in ((0, 0), (h-1, w-1)):
                    assert int(acc[di, dj]) == join(data[types[i+di]],
                                                    data[types[j+dj]], p, v)
                yield i, j, acc

    expected = R*(R+1)//2
    boundaries = np.arange(1, 64, dtype=np.uint64) << 55
    digest = hashlib.sha256()
    repeats = set()
    seen = distinct = excess = 0
    prev = None
    mingap = p
    with ExitStack() as stack:
        buckets = [stack.enter_context(tempfile.TemporaryFile()) for _ in range(64)]
        for i, j, tile in tiles():
            x = tile[np.triu_indices(len(tile))] if i == j else tile.ravel()
            seen += x.size
            x.sort()
            cuts = [0, *x.searchsorted(boundaries).tolist(), len(x)]
            for f, lo, hi in zip(buckets, cuts, cuts[1:]):
                if hi > lo:
                    f.write(memoryview(x[lo:hi]).cast("B"))
        assert seen == expected
        for f in buckets:
            f.seek(0)
            x = np.fromfile(f, dtype=np.uint64)
            if not x.size:
                continue
            x.sort()
            digest.update(x.astype("<u8", copy=False))
            if prev is not None:
                assert int(x[0]) > prev
                mingap = min(mingap, int(x[0])-prev)
            prev = int(x[-1])
            gaps = np.diff(x)
            if gaps.size:
                mingap = min(mingap, int(gaps.min()))
            dup = x[1:][gaps == 0]
            repeats.update(map(int, dup))
            excess += len(dup)
            distinct += len(x)-len(dup)
    assert distinct + excess == expected
    print("r, rooted types, pairs, distinct, excess, minimum gap, sorted LE64 SHA256:",
          r, R, seen, distinct, excess, mingap, digest.hexdigest(), flush=True)

    if repeats:
        keys = np.array(sorted(repeats), dtype=np.uint64)
        groups = {k: [] for k in repeats}
        for i, j, tile in tiles():
            for di, dj in zip(*np.nonzero(np.isin(tile, keys))):
                a, b = i+int(di), j+int(dj)
                if a <= b:
                    groups[int(tile[di, dj])].append((types[a], types[b]))
        assert sum(len(g)-1 for g in groups.values()) == excess
        verify_ties(r, groups)

for r in (11, 12, 13):
    run(r)
```
