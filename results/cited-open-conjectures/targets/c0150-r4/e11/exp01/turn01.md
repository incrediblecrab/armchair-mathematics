```python
from bisect import bisect_right
from collections import Counter
from math import comb, prod
from pathlib import Path
import platform
import shutil
import tempfile
import numpy as np

M = 2**61 - 1
den = [(1 - pow(3, j, M)) % M for j in range(1, 28)]
D = prod(den) % M
assert D != 0
L = [pow(d, -1, M) for d in den]  # L[k] = L(z^(k+1))
print("D27(3) mod M:", D)

sizes, children, factors = [], [], []
def multisets(rem, lo, stop):
    if rem == 0:
        yield ()
        return
    for i in range(lo, bisect_right(sizes, rem, lo, stop)):
        for t in multisets(rem - sizes[i], i, stop):
            yield (i,) + t

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return [v % M for v in c]

for n in range(1, 14):
    stop = len(sizes)
    for t in multisets(n-1, 0, stop):
        a = [1]
        for i in t:
            a = mul(a, factors[i])
        assert len(a) == n
        p = sum(x*y for x, y in zip(a, L)) % M
        factors.append((p,) + tuple((-x) % M for x in a))
        sizes.append(n)
        children.append(t)

r = Counter(sizes)
print("rooted counts:", [r[s] for s in range(1, 14)])
assert r[13] == 12486 and len(set(children)) == len(children)

# [x^26] prod_{s<=h} (1-x^s)^(-r[s]), differenced by largest size.
f = [1] + [0]*26
by_largest = []
for s in range(1, 14):
    g = [sum(f[k-j*s]*comb(r[s]+j-1, j) for j in range(k//s+1))
         for k in range(27)]
    assert f[s-1] == r[s]
    by_largest.append(g[26] - f[26])
    f = g
print("27-vertex trees by largest centroid branch (sizes 1..13):", by_largest)
print("total:", sum(by_largest))
assert sum(by_largest) == 751065460

# First exact subfamily: one arbitrary size-13 branch and thirteen leaves.
a = [1]
for _ in range(13):
    a = mul(a, factors[0])
w = [sum(x*L[i+j] for i, x in enumerate(a)) % M for j in range(14)]
vals = Counter(sum(x*y for x, y in zip(b, w)) % M
               for s, b in zip(sizes, factors) if s == 13)
print("profile (13,1^13): trees, distinct residues, tied unordered pairs:",
      sum(vals.values()), len(vals), sum(comb(k, 2) for k in vals.values()))

work = Path(tempfile.mkdtemp(prefix="ps27-", dir=".")).resolve()
A = np.zeros((len(sizes), 14), dtype="<u8")
C = np.full((len(sizes), 12), -1, dtype="<i4")
for i, (b, t) in enumerate(zip(factors, children)):
    A[i, :len(b)] = b
    C[i, :len(t)] = t
A.tofile(work / "factors.u64")
np.savez(work / "catalog.npz", sizes=np.array(sizes, dtype="u1"), children=C)
print("work:", work, "free scratch bytes:", shutil.disk_usage(work).free,
      "compiler:", shutil.which("c++"), "arch:", platform.machine(), flush=True)
```
