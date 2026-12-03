```python
from collections import Counter
from functools import cache
from math import comb, prod
import shutil
import tempfile
from pathlib import Path
import numpy as np

p = 998244353
points = (3, 9)
N = 31
D = tuple(prod(1 - pow(q, j, p) for j in range(1, N + 1)) % p for q in points)
assert all(D)
print("D31 mod p:", D, flush=True)
M = np.array([[pow(1 - pow(q, j, p), -1, p) for j in range(1, N + 1)]
              for q in points], dtype=np.uint64)

def profiles(total, largest):
    if total == 0:
        yield ()
    for k in range(min(total, largest), 0, -1):
        for rest in profiles(total - k, k):
            yield (k,) + rest

nr = {1: 1}
def class_count(profile):
    return prod(comb(nr[k] + t - 1, t) for k, t in Counter(profile).items())

for n in range(2, 17):
    nr[n] = sum(map(class_count, profiles(n - 1, n - 1)))
P = list(profiles(30, 15))
sizes = [class_count(a) for a in P]
assert sum(sizes) == 40330829030
print("profiles:", len(P), "classes:", sum(sizes),
      "largest profile:", max(zip(sizes, P)), flush=True)

# A word is 1, followed by its child words in descending (size, word)
# order, followed by 0. For each size, table indices increase by word.
word = {1: np.array([2], dtype=np.uint64)}
big = {1: np.array([0], dtype=np.uint8)}
first = {1: np.array([0], dtype=np.int32)}
H = {1: np.array([[[int(M[t, 0]), p - 1] for t in range(2)]], dtype=np.uint32)}

for d in range(1, 16):
    n = d + 1
    w = np.empty(nr[n], dtype=np.uint64)
    h = np.empty((nr[n], 2, n + 1), dtype=np.uint32)
    b = np.empty(nr[n], dtype=np.uint8)
    f = np.empty(nr[n], dtype=np.int32)
    pos = 0
    for k in range(1, d + 1):
        m = d - k
        # The remaining forest is represented by adding a temporary root.
        for r in np.flatnonzero(big[m + 1] <= k):
            lo = int(first[m + 1][r]) if big[m + 1][r] == k else 0
            sl = slice(pos, pos + nr[k] - lo)
            A = H[k][lo:].astype(np.uint64)
            B = (p - H[m + 1][r, :, 1:].astype(np.uint64)) % p
            C = np.zeros((len(A), 2, d + 1), dtype=np.uint64)
            for j in range(m + 1):
                C[:, :, j:j+k+1] += A * B[:, j:j+1]
            C %= p
            # F=z*C; H=L(F)-F. At most 16 products occur in this sum.
            h[sl, :, 0] = (C * M[:, :d+1]).sum(axis=2) % p
            h[sl, :, 1:] = (p - C) % p
            tail = word[m + 1][r] & np.uint64((1 << (2*m + 1)) - 1)
            w[sl] = (np.uint64(1 << (2*d + 1))
                     | (word[k][lo:] << (2*m + 1)) | tail)
            b[sl] = k
            f[sl] = np.arange(lo, nr[k], dtype=np.int32)
            pos = sl.stop
    assert pos == nr[n]
    ix = w.argsort()
    word[n], H[n], big[n], first[n] = w[ix], h[ix], b[ix], f[ix]
    assert np.all(word[n][1:] > word[n][:-1])
print("canonical rooted tables through order 16:", list(nr.values()), flush=True)

# First global batch: every limb-size profile contributes. Fix all limbs
# except a largest one to index 0; vary that limb over indices 0..1023
# or its whole table, whichever is smaller.
@cache
def fixed_forest(a):
    if not a:
        return np.ones((2, 1), dtype=np.uint64)
    k = a[0]
    A = H[k][0].astype(np.uint64)
    B = fixed_forest(a[1:])
    return np.array([np.convolve(A[t], B[t]) % p for t in range(2)])

cap = 1024
starts = [0]
for a in P:
    starts.append(starts[-1] + min(cap, nr[a[0]]))
keys = np.empty(starts[-1], dtype=np.uint64)
for i, a in enumerate(P):
    k = a[0]
    B = fixed_forest(a[1:])
    moments = np.zeros((2, k + 1), dtype=np.uint64)
    for j in range(k + 1):
        for l in range(0, B.shape[1], 16):
            u = min(l + 16, B.shape[1])
            moments[:, j] += (B[:, l:u] * M[:, j+l:j+u]).sum(axis=1) % p
    moments %= p
    A = H[k][:min(cap, nr[k])].astype(np.uint64)
    ev = (A * moments).sum(axis=2) % p
    keys[starts[i]:starts[i+1]] = (ev[:, 0] << 30) | ev[:, 1]

# Independent check for the 30-leaf star by inclusion-exclusion on its edges.
star = tuple(sum((-1)**j * comb(30, j) * pow(1-q, -(30-j), p)
                 * pow(1-pow(q, j+1, p), -1, p) for j in range(31)) % p
             for q in points)
assert int(keys[starts[P.index((1,) * 30)]]) == (star[0] << 30) | star[1]

v, c = np.unique(keys >> 30, return_counts=True)
print("batch classes:", len(keys), "fully covered profiles:",
      sum(s == starts[i+1] - starts[i] for i, s in enumerate(sizes)),
      "q=3 distinct:", len(v), "q=3 tied unordered pairs:", int((c*(c-1)//2).sum()))
del v, c
order = keys.argsort()
ordered = keys[order]
ties = np.flatnonzero(ordered[1:] == ordered[:-1])
print("distinct joint keys:", len(keys)-len(ties), "star residues:", star)
if len(ties):
    def decode_index(ix):
        import bisect
        i = bisect.bisect_right(starts, ix) - 1
        a = P[i]
        return tuple([int(word[a[0]][ix-starts[i]])] +
                     [int(word[k][0]) for k in a[1:]])
    for key in np.unique(ordered[ties]):
        lo, hi = ordered.searchsorted(key, "left"), ordered.searchsorted(key, "right")
        print("joint tie:", (int(key) >> 30, int(key) % (1 << 30)),
              "centroid limb words:", [decode_index(int(i)) for i in order[lo:hi]])

free = shutil.disk_usage(".").free
print("working-volume free GiB:", free // (1 << 30), "C++ compiler:", bool(shutil.which("c++")))
if free >= 512 * (1 << 20):
    run = Path(tempfile.mkdtemp(prefix="ps31-", dir="."))
    np.savez(run / "limbs.npz", **{k+str(n): arr for k, tab in
             (("H", H), ("W", word), ("B", big), ("I", first)) for n, arr in tab.items()})
    np.save(run / "pilot-keys.npy", keys)
    print("reusable batch and tables:", str(run), flush=True)
```
