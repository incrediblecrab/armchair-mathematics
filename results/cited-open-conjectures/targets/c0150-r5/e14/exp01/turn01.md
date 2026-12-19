```python
import hashlib, math, operator, os, platform, shutil, tempfile, time
from pathlib import Path
import numpy as np

start = time.monotonic()
p = 2**61 - 1
inv = [None] + [pow(1 - 3**j, -1, p) for j in range(1, 30)]
work = Path(tempfile.mkdtemp(prefix="tree29-", dir="."))
print("workspace", work, "architecture", platform.machine(),
      "compiler", shutil.which("c++"), "free_disk_bytes", shutil.disk_usage(work).free,
      flush=True)

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % p for x in c)

# P_T = F_T/z; H_T = S_T - F_T. Decompose a child multiset into
# its largest child and a rooted tree representing the remaining children.
lo = [0] * 16
lead, tail, P, H = [], [], [], []
def store(b, v, poly):
    s = sum(x*y for x, y in zip(poly, inv[1:])) % p
    lead.append(b)
    tail.append(v)
    P.append(poly)
    H.append((s,) + tuple(-x % p for x in poly))

for n in range(1, 15):
    lo[n] = len(H)
    if n == 1:
        store(-1, -1, (1,))
    for k in range(1, n):
        for v in range(lo[n-k], lo[n-k+1]):
            for b in range(max(lo[k], lead[v]), lo[k+1]):
                store(b, v, mul(P[v], H[b]))
lo[15] = len(H)
R = [lo[k+1] - lo[k] for k in range(1, 15)]
assert R == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]
table = np.zeros((len(H), 15), dtype="<u8")
for i, row in enumerate(H):
    table[i, :len(row)] = row
np.savez(work/"catalog.npz", lo=np.asarray(lo, dtype="<i4"),
         lead=np.asarray(lead, dtype="<i4"), tail=np.asarray(tail, dtype="<i4"),
         H3=table)

counts = [1] + [0]*28
by_max = []
for k, r in enumerate(R, 1):
    old = counts
    counts = [sum(old[s-k*j]*math.comb(r+j-1, j) for j in range(s//k+1))
              for s in range(29)]
    by_max.append(counts[28] - old[28])
assert counts[28] == 5469566585
print("exact census by largest centroid branch size 1..14:", by_max, flush=True)

# First global batch: every size profile, with an arbitrary largest
# branch and all other branches rooted stars (including singleton stars).
def profiles(s, cap):
    if not s:
        yield ()
    for k in range(min(s, cap), 0, -1):
        for rest in profiles(s-k, k):
            yield (k,) + rest

def dot(a, b):
    return sum(map(operator.mul, a, b)) % p

jobs = []
for prof in profiles(28, 14):
    k = prof[0]
    poly = (1,)
    for j in prof[1:]:
        poly = mul(poly, H[lo[j]])
    W = tuple(dot(poly, inv[1+j:]) for j in range(k+1))
    for b in (lo[k], lo[k+1]-1):
        assert dot(W, H[b]) == dot(mul(poly, H[b]), inv[1:])
    jobs.append((prof, W))

total = sum(R[prof[0]-1] for prof, W in jobs)
a = np.empty(total, dtype="<u8")
pos = 0
for prof, W in jobs:
    k = prof[0]
    num = R[k-1]
    a[pos:pos+num] = np.fromiter((dot(W, H[b]) for b in range(lo[k], lo[k+1])),
                                 dtype="<u8", count=num)
    pos += num
assert pos == total
a.sort()
ties = set(map(int, a[1:][a[1:] == a[:-1]]))
print("pilot profiles", len(jobs), "trees", total, "distinct", total-int(np.count_nonzero(a[1:] == a[:-1])),
      "sorted_le64_sha256", hashlib.sha256(memoryview(a)).hexdigest(), flush=True)
if ties:
    for prof, W in jobs:
        k = prof[0]
        for b in range(lo[k], lo[k+1]):
            r = dot(W, H[b])
            if r in ties:
                print("pilot tie", r, "centroid child IDs", (b,) + tuple(lo[j] for j in prof[1:]))
print("elapsed_seconds", round(time.monotonic()-start, 2), flush=True)
```
