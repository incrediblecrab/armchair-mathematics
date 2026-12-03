```python
import itertools
import math
from collections import Counter
import numpy as np

def profile(code):
    return (0,) + tuple((int(code) >> (3*i)) & 7 for i in range(7))

# Bit 8*u+v represents (u,v) in C8 x C8.
def shift(mask, u, v):
    u, v = u % 8, v % 8
    if v:
        lo = np.uint64(0x0101010101010101 * ((1 << v) - 1))
        mask = ((mask << v) & ~lo) | ((mask >> (8-v)) & lo)
    if u:
        mask = (mask << (8*u)) | (mask >> (64-8*u))
    return mask

def enumerate_masks():
    # State rows: all selections; selections with at least one singleton.
    old = {0: np.array([[1], [0]], dtype=np.uint64)}
    width = 1
    for i in range(8):
        choices = range(1 if i == 0 else 8)
        new = {}
        for k in range(max(0, 8-2*(7-i)), min(8, 2*(i+1))+1):
            a = np.zeros((2, len(choices)*width), dtype=np.uint64)
            for v in choices:
                dst = a[:, v*width:(v+1)*width]
                if k in old:
                    dst[:] = old[k]
                if k-1 in old:
                    dst |= shift(old[k-1][0], i, v)
                if k-2 in old:
                    dst |= shift(old[k-2], 2*i, 2*v)
            new[k] = a
        old = new
        width *= len(choices)
    return old[8][1].copy()

def reflected(m):
    m = int(m)
    out = 0
    while m:
        b = m & -m
        u, v = divmod(b.bit_length()-1, 8)
        out |= 1 << (8*((4-u) % 8) + (-v) % 8)
        m ^= b
    return out

def count_table(points, horizontal_modulus):
    d = np.zeros((17, horizontal_modulus, 16), dtype=np.int32)
    d[0, 0, 0] = 1
    for t, (x, y) in enumerate(points, 1):
        k = min(t, 16)
        # roll materializes the pre-update counts for all source lengths.
        d[1:k+1] += np.roll(d[:k], (x, y), axis=(1, 2))
    assert int(d[16].sum()) == math.comb(len(points), 16)
    return d

def core(e, o):
    return [(2*i+s, f[i]+v) for s, f in enumerate((profile(e), profile(o)))
            for i in range(8) for v in (0, 8)]

def run():
    masks = enumerate_masks()
    assert len(masks) == 8**7
    # Independent multiplicity-vector check of bit layout, flags and encoding.
    q = np.array([a for a in itertools.product(range(3), repeat=8)
                  if sum(a) == 8 and 1 in a], dtype=int)
    u = q @ np.arange(8) % 8
    samples = [0, 8**7-1] + list(np.random.default_rng(16).integers(8**7, size=48))
    for c in samples:
        bits = 8*u + (q @ profile(c)) % 8
        assert int(masks[c]) == sum(1 << int(b) for b in set(bits))

    kinds, inv, freq = np.unique(masks, return_inverse=True, return_counts=True)
    del masks
    inv = inv.reshape(-1)
    sizes = np.array([int(m).bit_count() for m in kinds])
    refl = np.array([reflected(m) for m in kinds], dtype=np.uint64)
    bysize = np.argsort(sizes)
    sorted_sizes = sizes[bysize]
    joins = []
    for g, m in enumerate(kinds):
        eligible = bysize[:np.searchsorted(sorted_sizes, 64-sizes[g], side="right")]
        partners = eligible[(m & refl[eligible]) == 0]
        joins.extend((g, int(h)) for h in partners)

    active = sorted({g for pair in joins for g in pair})
    active_count = sum(int(freq[g]) for g in active)
    pairs = sum(int(freq[g])*int(freq[h]) for g, h in joins)
    print("normalized half-profiles:", 8**7, "distinct masks:", len(kinds))
    print("normalized ordered cores:", 8**14, "disjoint ordered mask pairs:", len(joins))
    print("participating masks:", len(active), "participating half-profiles:", active_count,
          "surviving ordered cores:", pairs, flush=True)
    if not pairs:
        return
    if active_count > 15000 or pairs > 5000000:
        print("Exact-count stage deferred; largest surviving mask blocks:",
              sorted((int(freq[g])*int(freq[h]) for g, h in joins), reverse=True)[:12])
        return

    order = np.argsort(inv, kind="stable")
    offsets = np.r_[0, np.cumsum(freq)]
    codes = {g: order[offsets[g]:offsets[g+1]].copy() for g in active}
    del order, inv

    # Odd-half length k must be even. In half coordinates the required
    # odd index sum is -u-k/2, since the actual horizontal sum is 2(u+u')+k.
    K = np.arange(0, 17, 2)[:, None, None]
    U = np.arange(8)[None, :, None]
    V = np.arange(16)[None, None, :]
    left, right = {}, {}
    for g in active:
        left[g] = np.empty((len(codes[g]), 9*8*16), dtype=np.int32)
        right[g] = np.empty_like(left[g])
        for j, c in enumerate(codes[g]):
            f = profile(c)
            d = count_table([(i, f[i]+v) for i in range(8) for v in (0, 8)], 8)
            left[g][j] = d[16-K, U, V].ravel()
            right[g][j] = d[K, (-U-K//2) % 8, (-V) % 16].ravel()

    hist = Counter()
    avoiding = extension_tests = passing = 0
    least_extension = greatest_extension = None
    for block, (g, h) in enumerate(joins):
        # Nonnegative dot products bounded by C(32,16) < 2^31.
        z = left[g] @ right[h].T
        values, multiplicities = np.unique(z, return_counts=True)
        hist.update({int(v): int(n) for v, n in zip(values, multiplicities)})
        if block < 12:
            pts = core(codes[g][0], codes[h][0])
            assert int(z[0, 0]) == int(count_table(pts, 16)[16, 0, 0])
        for a, b in zip(*np.nonzero(z == 0)):
            e, o = int(codes[g][a]), int(codes[h][b])
            pts = core(e, o)
            occupied = set(pts)
            assert len(occupied) == 32
            d = count_table(pts, 16)
            assert d[16, 0, 0] == 0
            avoiding += 1
            ext_counts = []
            for x, y in itertools.product(range(16), repeat=2):
                if (x, y) in occupied:
                    continue
                n = int(d[15, (-x) % 16, (-y) % 16])
                ext_counts.append(n)
                if n == 0:
                    full = pts + [(x, y)]
                    exact = int(count_table(full, 16)[16, 0, 0])
                    assert len(set(full)) == 33 and exact == 0
                    passing += 1
                    if passing <= 10:
                        print("CERTIFIED: even profile", profile(e), "odd profile", profile(o),
                              "w", (x, y), "full D16(0)", exact, flush=True)
            assert len(ext_counts) == 224
            extension_tests += len(ext_counts)
            lo, hi = min(ext_counts), max(ext_counts)
            least_extension = lo if least_extension is None else min(least_extension, lo)
            greatest_extension = hi if greatest_extension is None else max(greatest_extension, hi)
            if avoiding <= 16:
                print("avoiding core:", profile(e), profile(o), "extension D15 range:", lo, hi)
    assert sum(hist.values()) == pairs and hist[0] == avoiding
    print("survivor D16 spectrum:", sorted(hist.items()) if len(hist) <= 40 else
          (len(hist), "distinct counts; least positive", min(v for v in hist if v), "max", max(hist)))
    print("avoiding normalized cores:", avoiding, "outside-point tests:", extension_tests,
          "passing 33-sets (core,w):", passing, "outside D15 range:", least_extension, greatest_extension)

run()
```
