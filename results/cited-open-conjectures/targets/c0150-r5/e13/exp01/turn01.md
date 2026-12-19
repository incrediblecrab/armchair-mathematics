```python
import hashlib
import json
import math
import shutil
import tempfile
import time
from pathlib import Path

import numpy as np

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="tree28-", dir=".")).resolve()
print("work:", work, "free disk bytes:", shutil.disk_usage(work).free,
      "C compiler:", shutil.which("cc"), flush=True)

P = (1 << 61) - 1
forests = [[()]]
children, sizes = [], []
ids = [[] for _ in range(15)]
for n in range(1, 15):
    ids[n] = range(len(children), len(children) + len(forests[n-1]))
    children.extend(forests[n-1])
    sizes.extend([n] * len(ids[n]))
    if n < 14:
        row = []
        for k in range(1, n+1):
            for prefix in forests[n-k]:
                lo = max(ids[k].start, prefix[-1] if prefix else 0)
                row.extend(prefix + (i,) for i in range(lo, ids[k].stop))
        forests.append(row)
counts = [len(g) for g in ids]
assert counts[1:] == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]
(work / "children.json").write_text(json.dumps(children, separators=(",", ":")))
print("rooted counts:", counts[1:])

# Independent multiset count: [x^27] product (1-x^k)^(-counts[k]).
a = [1] + [0]*27
for k in range(1, 14):
    a = [sum(a[d-k*j] * math.comb(counts[k]+j-1, j)
             for j in range(d//k+1)) for d in range(28)]
bic = math.comb(counts[14]+1, 2)
assert (a[27], bic) == (1479817181, 543625851)
print("unique / bicentroid / total:", a[27], bic, a[27]+bic)

def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return [v % P for v in c]

def table(q):
    L = [0] + [pow(1-q**j, -1, P) for j in range(1, 29)]
    H = []
    for ch in children:
        f = [1]
        for i in ch:
            f = mul(f, H[i])
        s = sum(x*L[j] for j, x in enumerate(f, 1)) % P
        H.append([s] + [(-x) % P for x in f])
    data = np.zeros((len(H), 15), dtype="<u8")
    for i, h in enumerate(H):
        data[i, :len(h)] = h
    np.save(work / f"H{q}.npy", data, allow_pickle=False)
    return H, L

# Start the pooled search with two complete slices. Tree identifiers are
# (B,i,j) for joined halves, or (U,child IDs...) for a new centroid.
def slices(H, L):
    i = ids[14].start
    w = [H[i][0]] + [
        -sum(H[i][k]*L[k+j] for k in range(1, 15)) % P for j in range(1, 15)]
    for j in ids[14]:
        yield ("B", i, j), sum(x*y for x,y in zip(w,H[j])) % P
    i = ids[13].start
    prefix = mul(H[0], H[i])
    w = [sum(x*L[1+k+j] for k,x in enumerate(prefix)) % P for j in range(14)]
    for j in ids[13]:
        yield ("U", 0, i, j), sum(x*y for x,y in zip(w,H[j])) % P

H, L = table(3)
# Direct edge inclusion-exclusion for the order-28 star.
f = [1]
for _ in range(27):
    f = mul(f, H[0])
star = sum(x*L[j] for j,x in enumerate(f,1)) % P
assert star == sum((-1)**k * math.comb(27,k)*L[k+1]*pow(L[1],27-k,P)
                   for k in range(28)) % P
buckets = {}
for key, value in slices(H,L):
    buckets.setdefault(value, []).append(key)
ties = {r:g for r,g in buckets.items() if len(g)>1}
del H
H2, L2 = table(2)
wanted = {t for g in ties.values() for t in g}
second = {t:r for t,r in slices(H2,L2) if t in wanted} if wanted else {}
print("order-28 star residue at 3:", star)
print("pooled slices: trees", counts[14]+counts[13], "distinct", len(buckets),
      "ties with q=2 retests:", [(r, [(t,second[t]) for t in g]) for r,g in ties.items()])
print("slice sorted-residue SHA-256:",
      hashlib.sha256(np.array(sorted(r for r,g in buckets.items() for _ in g),
                              dtype="<u8").tobytes()).hexdigest())
print("elapsed seconds:", round(time.monotonic()-start, 2), flush=True)
```
