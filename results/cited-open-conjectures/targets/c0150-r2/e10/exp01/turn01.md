```python
import math
import shutil
import tempfile
import time
from functools import cache
from itertools import chain, combinations_with_replacement
from pathlib import Path

import numpy as np

P = 998244353
points = (3, 9)
inv = np.zeros((2, 29), dtype=np.uint64)
den = []
for a, q in enumerate(points):
    d = 1
    for j in range(1, 29):
        f = (1 - pow(q, j, P)) % P
        assert f != 0
        d = d * f % P
        inv[a, j] = pow(f, -1, P)
    den.append(d)
print("D28 at (3,9):", den)

# Global rooted IDs increase by order. Each child tuple is nondecreasing.
lo, hi = [0] * 15, [0] * 15
forests = [[()]]
children = []
order = []
for s in range(1, 15):
    m = s - 1
    if m:
        rows = []
        for k in range(1, m + 1):
            for rest in forests[m - k]:
                first = max(lo[k], rest[-1]) if rest else lo[k]
                rows.extend(rest + (j,) for j in range(first, hi[k]))
        forests.append(rows)
    lo[s] = len(children)
    children.extend(forests[m])
    order.extend([s] * len(forests[m]))
    hi[s] = len(children)
r = [b - a for a, b in zip(lo, hi)]
print("Rooted counts, orders 1..14:", r[1:])

ways = [1] + [0] * 27
unique_counts = []
rest_rows = []
for k in range(1, 14):
    mult = [math.comb(r[k] + j - 1, j) for j in range(27 // k + 1)]
    new = [
        sum(mult[j] * ways[n - j*k] for j in range(n // k + 1))
        for n in range(28)
    ]
    unique_counts.append(new[27] - ways[27])
    rest_rows.append(new[27 - k])
    ways = new
bicount = math.comb(r[14] + 1, 2)
print("Unique-centroid counts by largest limb order 1..13:", unique_counts)
print("Rest-forest counts after extracting one largest limb:", rest_rows)
print("Class totals U, B, pooled:", ways[27], bicount, ways[27] + bicount)
assert ways[27] + bicount == 2023443032

# H[0]=S and H[j]=-[z^j]F for j>0. All unreduced uint64 dot
# products below contain at most 15 products of canonical field residues.
assert 15 * (P - 1)**2 < 2**64
H = np.zeros((len(children), 2, 15), dtype=np.uint32)
for t, kids in enumerate(children):
    s = order[t]
    for a in range(2):
        f_over_z = np.ones(1, dtype=np.uint64)
        for u in kids:
            h = H[u, a, :order[u]+1].astype(np.uint64)
            f_over_z = np.convolve(f_over_z, h) % P
        H[t, a, 0] = int(f_over_z @ inv[a, 1:s+1]) % P
        H[t, a, 1:s+1] = (P - f_over_z) % P

work = Path(tempfile.mkdtemp(prefix="tree28-", dir="."))
offset = np.array([0] + [len(c) for c in children], dtype=np.int32).cumsum(dtype=np.int32)
np.savez(work / "catalog.npz", H=H, inv=inv, lo=lo, hi=hi, offset=offset,
         child=np.fromiter(chain.from_iterable(children), dtype=np.int32))
print("Catalogue:", work, "free disk GiB:", shutil.disk_usage(work).free // 2**30,
      "C++ compiler available:", bool(shutil.which("c++")))

# First pooled tranche: the entire U profile (7,7,13), including
# repeated order-7 limbs, and all B trees with identical rooted halves.
pairs7 = list(combinations_with_replacement(range(lo[7], hi[7]), 2))
u_count = len(pairs7) * r[13]
hank_u = 1 + np.add.outer(np.arange(15), np.arange(14))
hank_b = 2 + np.add.outer(np.arange(14), np.arange(14))
forms, large = [], []
diag = np.empty((2, r[14]), dtype=np.uint64)
for a in range(2):
    h7 = H[lo[7]:hi[7], a, :8].astype(np.uint64)
    rest = np.stack([np.convolve(h7[i-lo[7]], h7[j-lo[7]]) % P for i, j in pairs7])
    forms.append((rest @ inv[a, hank_u]) % P)
    large.append(H[lo[13]:hi[13], a, :14].astype(np.uint64).T)
    nf = H[lo[14]:hi[14], a, 1:15].astype(np.uint64)
    equal = ((((nf @ inv[a, hank_b]) % P) * nf).sum(axis=1)) % P
    s = H[lo[14]:hi[14], a, 0].astype(np.uint64)
    diag[a] = ((s*s) % P + P - equal) % P

    # Independent inclusion-exclusion for the joined pair of 13-leaf stars.
    assert children[lo[14]] == (lo[1],) * 13
    v = [int(x) for x in inv[a]]
    c = [(-1)**i * math.comb(13, i) * pow(v[1], 13-i, P) for i in range(14)]
    star = sum(c[i] * v[i+1] for i in range(14)) % P
    same = sum(c[i]*c[j]*v[i+j+2] for i in range(14) for j in range(14))
    assert int(diag[a, 0]) == (star*star - same) % P

def batches():
    for i in range(0, len(pairs7), 32):
        x = (forms[0][i:i+32] @ large[0]) % P
        y = (forms[1][i:i+32] @ large[1]) % P
        yield i*r[13], ((x << 30) | y).ravel()
    yield u_count, (diag[0] << 30) | diag[1]

@cache
def enc(t):
    return "(" + "".join(sorted(enc(u) for u in children[t])) + ")"

def decode(i):
    if i >= u_count:
        return "B" + enc(lo[14] + i - u_count) * 2
    a, b = divmod(i, r[13])
    limbs = pairs7[a] + (lo[13] + b,)
    return "U(" + "".join(sorted(enc(u) for u in limbs)) + ")"

start = time.monotonic()
keys = np.empty(u_count + r[14], dtype=np.uint64)
written = 0
for i, batch in batches():
    assert i == written
    keys[i:i+len(batch)] = batch
    written += len(batch)
assert written == len(keys)
print("Tranche U, B, pooled:", u_count, r[14], written)
print("Evaluation seconds:", round(time.monotonic() - start, 3))
for i in (0, u_count):
    print("Checkpoint:", decode(i), divmod(int(keys[i]), 1 << 30))
keys.sort()

def tied_pairs(shift):
    total, last, trailing = 0, -1, 0
    survivors = set()
    for i in range(0, len(keys), 262144):
        vals, counts = np.unique(keys[i:i+262144] >> shift, return_counts=True)
        total += int(counts @ (counts - 1)) // 2
        if not shift:
            survivors.update(map(int, vals[counts > 1]))
        if int(vals[0]) == last:
            total += trailing * int(counts[0])
            if not shift:
                survivors.add(last)
        trailing = int(counts[-1]) + (trailing if int(vals[-1]) == last else 0)
        last = int(vals[-1])
    return total, survivors

first, _ = tied_pairs(30)
both, survivors = tied_pairs(0)
print("Tranche unordered pairs tied at 3, at both:", first, both)
if survivors:
    targets = np.array(sorted(survivors), dtype=np.uint64)
    for i, batch in batches():
        for j in np.flatnonzero(np.isin(batch, targets)):
            print("Survivor:", divmod(int(batch[j]), 1 << 30), decode(i + int(j)))
```
