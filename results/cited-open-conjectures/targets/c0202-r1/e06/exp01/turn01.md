```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from math import comb
import numpy as np

def invgray(x):
    r = x.copy()
    for s in (1, 2, 4, 8, 16, 32):
        r ^= r >> s
    return r

def rot(x, n):
    return ((x << 1) & np.uint64((1 << n) - 1)) | (x >> (n - 1))

def sources(n, w):
    # Every necklace in the layer has a rotation with bit 0 set.
    bits = [1 << j for j in range(1, n)]
    if w == 3:
        it = (1 | a | b for a, b in combinations(bits, 2))
    else:
        it = (1 | a | b | c | d for a, b, c, d in combinations(bits, 4))
    x = np.fromiter(it, dtype=np.uint64, count=comb(n - 1, w - 1))
    least = invgray(x)
    for _ in range(1, n):
        x = rot(x, n)
        np.minimum(least, invgray(x), out=least)
    a = np.unique(least)
    assert len(a) * n == comb(n, w)
    return a

def flip_table(a, n, masks):
    # Bit j is numbered from the LSB. After k left rotations it is
    # bit (j+k)%n; flipping it complements that rank bit and all lower ones.
    x = a ^ (a >> 1)
    table = np.full((len(a), n), 1 << n, dtype=np.uint64)
    tmp = np.empty_like(table)
    for k in range(n):
        r = a if k == 0 else invgray(x)
        np.bitwise_xor(r[:, None], masks[k], out=tmp)
        np.minimum(table, tmp, out=table)
        x = rot(x, n)
    return table

def literal_min(x, n):
    # Independent check using the paper's prefix-parity definition.
    best = 1 << n
    for _ in range(n):
        r = p = 0
        for i in reversed(range(n)):
            p ^= (x >> i) & 1
            r = 2*r + p
        best = min(best, r)
        x = ((2*x) & ((1 << n) - 1)) | (x >> (n - 1))
    return best

def witness(a, n):
    a = int(a)
    x = a ^ (a >> 1)
    assert literal_min(x, n) == a
    t = [literal_min(x ^ (1 << j), n) for j in range(n)]
    return dict(rank=a, word=format(x, f"0{n}b"), flip_minima_LSB_first=t,
                F=min((b for b in t if b > a), default=None))

for n in (53, 59, 61):
    inf = 1 << n
    masks = np.array([[(1 << (1 + (j+k) % n)) - 1 for j in range(n)]
                      for k in range(n)], dtype=np.uint64)
    layers = []
    for w in (3, 5):
        a = sources(n, w)
        f = np.empty_like(a)
        for i in range(0, len(a), 384):
            b = a[i:i+384]
            t = flip_table(b, n, masks)
            f[i:i+len(b)] = np.min(t, axis=1, where=t > b[:, None], initial=inf)
        for i in (0, len(a)//2, len(a)-1):
            cert = witness(a[i], n)
            assert cert["F"] == (None if f[i] == inf else int(f[i]))
            assert cert["flip_minima_LSB_first"] == flip_table(a[i:i+1], n, masks)[0].tolist()

        ok = f != inf
        target_weights = Counter(int(x).bit_count() for x in (f[ok] ^ (f[ok] >> 1)))
        digest = sha256(np.column_stack((a, f)).astype("<u8", copy=False).tobytes()).hexdigest()
        print(dict(n=n, weight=w, sources=len(a), no_forward=int((~ok).sum()),
                   distinct_targets=len(np.unique(f[ok])), target_weights=dict(sorted(target_weights.items())),
                   forward_gap_gt_one=int(np.sum(f[ok] - a[ok] > 1)),
                   sha256_sorted_rank_F_pairs_LE64=digest), flush=True)
        if not ok.all():
            print("NO FORWARD NEIGHBOR", witness(a[~ok][0], n), flush=True)
        layers.append((a, f))

    a = np.concatenate([p[0] for p in layers])
    f = np.concatenate([p[1] for p in layers])
    targets, counts = np.unique(f[f != inf], return_counts=True)
    dup = targets[counts > 1]
    f3, f5 = (p[1] for p in layers)
    cross = np.intersect1d(f3[f3 != inf], f5[f5 != inf])
    print(dict(n=n, total_sources=len(a), occupied_buckets=len(targets),
               duplicate_buckets=len(dup), cross_layer_buckets=len(cross),
               max_bucket_size=int(counts.max())), flush=True)
    if len(dup):
        h = cross[0] if len(cross) else dup[0]
        if len(cross):
            pair = sorted(int(aa[ff == h][0]) for aa, ff in layers)
        else:
            pair = sorted(map(int, a[f == h]))[:2]
        print("FORK", n, "target", int(h), flush=True)
        for r in pair:
            cert = witness(r, n)
            assert cert["F"] == int(h)
            print(cert, flush=True)
```
