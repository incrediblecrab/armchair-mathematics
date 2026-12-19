```python
import math
import tempfile
from pathlib import Path
import numpy as np

# A strict win with a selected 3-mask R uses only holes in its three
# stars. In each star, every selected hole belongs to >=2 OTHER stars.
n = 31
out = Path(tempfile.mkdtemp(prefix="translate31-"))
U = np.uint32
p = [pow(3, j, n) for j in range(30)]
assert len(set(p)) == 30

def tables(points):
    sums = np.zeros(1, dtype=np.int16)
    masks = np.zeros(1, dtype=U)
    for x in points:
        sums = np.concatenate((sums, (sums + x) % n))
        masks = np.concatenate((masks, masks | U(1 << x)))
    return sums, masks

ls, lm = tables(p[:15])
hs, hm = tables(p[15:])
pc = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)
def pop(x):
    return pc[x & U(65535)] + pc[x >> U(16)]

def rot(x, s, width):
    return ((x << U(s)) & U((1 << width) - 1)) | (x >> U(width - s))

# Each translation orbit has one representative with sum(C)=0,
# since translating by t adds |C|t. Multipliers now act as rotations
# on the 30 nonzero coordinates indexed by discrete log base 3.
parts = []
for r in range(n):
    lo = np.flatnonzero(ls == r).astype(U)
    hi = np.flatnonzero(hs == (-r) % n).astype(U)
    x = ((hi[:, None] << U(15)) | lo).ravel()
    for j in range(1, 30):
        x = x[x <= rot(x, j, 30)]
    natural = lm[x & U(32767)] | hm[x >> U(15)]
    parts.extend((natural, natural | U(1)))
reps = np.concatenate(parts)
sizes = pop(reps)

def orbit_count(c):
    # Independent Burnside count. A nonidentity multiplier of order d
    # fixes one point and has 30/d cycles of length d.
    z = math.comb(31, c)
    for d in (2, 3, 5, 6, 10, 15, 30):
        phi = sum(math.gcd(i, d) == 1 for i in range(1, d + 1))
        z += 31 * phi * sum(math.comb(30 // d, (c-e) // d)
                            for e in (0, 1) if (c-e) % d == 0)
    assert z % 930 == 0
    return z // 930

choose = np.array([[math.comb(i, j) if j <= i else 0 for j in range(32)]
                   for i in range(32)], dtype=np.int64)
pow2 = np.array([1 << i for i in range(32)], dtype=np.int64)
pending = {}
print("c affine_classes after_pair_incidence after_level_bounds", flush=True)
for c in range(10, 28):
    a = reps[sizes == c]
    assert len(a) == orbit_count(c)
    survivors = []
    pair_pass = 0
    for start in range(0, len(a), 32768):
        v = a[start:start + 32768]
        d = np.array([pop(v & rot(v, s, 31)) for s in range(1, 16)])
        # +/-s contribute equally. Dividing the double incidence count
        # by 2 leaves exactly the sum over s=1,...,15 as an upper bound.
        keep = 3 * pow2[d].sum(axis=0) > (1 << c)
        v, d = v[keep], d[:, keep]
        pair_pass += len(v)
        if not len(v):
            continue
        ub = np.zeros(len(v), dtype=np.int64)
        for k in range(c + 1):
            ub += np.minimum(choose[c, k], choose[d, k].sum(axis=0))
        survivors.append(v[3 * ub > (1 << c)])
    pend = np.concatenate(survivors) if survivors else np.empty(0, dtype=U)
    pending[f"c{c}"] = pend
    print(c, len(a), pair_pass, len(pend), flush=True)
np.savez_compressed(out / "pending.npz", **pending)
print("remaining affine classes:", sum(map(len, pending.values())))
print("remaining C masks (bit i = coordinate i):", out / "pending.npz")
```
