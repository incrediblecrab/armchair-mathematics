```python
from collections import defaultdict
from hashlib import sha256
from math import comb, prod
from pathlib import Path
import shutil
import tempfile
import numpy as np

M = 2**61 - 1
work = Path(tempfile.mkdtemp(prefix="ps28-", dir="."))
print("workspace:", work, "free GiB:", shutil.disk_usage(work).free // 2**30,
      "C++ compiler:", shutil.which("c++"), flush=True)

# A rooted-tree ID specifies its sorted child IDs. IDs are grouped by order.
children, spans = [], [range(0)]
def multisets(rem, lo=0):
    if rem == 0:
        yield ()
        return
    for s in range(1, rem // 2 + 1):
        for i in range(max(lo, spans[s].start), spans[s].stop):
            for tail in multisets(rem - s, i):
                yield (i,) + tail
    for i in range(max(lo, spans[rem].start), spans[rem].stop):
        yield (i,)

for s in range(1, 15):
    first = len(children)
    children.extend(multisets(s - 1))
    spans.append(range(first, len(children)))
assert len(spans[13]) == 12486 and len(spans[14]) == 32973
assert len(set(children)) == len(children)

# [x^27] of the branch-multiset generating function, by largest branch.
counts = [1] + [0] * 27
by_largest = []
for k in range(1, 14):
    r = len(spans[k])
    new = [sum(counts[d-k*j] * comb(r+j-1, j) for j in range(d//k + 1))
           for d in range(28)]
    by_largest.append(new[27] - counts[27])
    counts = new
two = comb(len(spans[14]) + 1, 2)
print("rooted counts:", [len(s) for s in spans[1:]])
print("one-centroid counts by largest branch 1..13:", by_largest)
print("census (one, two, pooled):", counts[27], two, counts[27] + two)
assert (counts[27], two, counts[27] + two) == (1479817181, 543625851, 2023443032)

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return [v % M for v in c]

offsets = [0]
flat = []
for ch in children:
    flat.extend(ch)
    offsets.append(len(flat))
data = dict(offsets=np.asarray(offsets, dtype="<u4"), child=np.asarray(flat, dtype="<u4"),
            starts=np.asarray([s.start for s in spans[1:]] + [len(children)], dtype="<u4"))
pilot = {}
for q in (3, 9):
    den = [(1 - pow(q, j, M)) % M for j in range(1, 29)]
    D = prod(den) % M
    print(f"D_28({q}) mod M:", D, flush=True)
    assert D
    h = [None] + [pow(x, -1, M) for x in den]
    F, P, forbid = [], [], []
    for ch in children:
        f = [0, 1]
        for i in ch:
            f = mul(f, forbid[i])
        p = sum(f[j]*h[j] for j in range(1, len(f))) % M
        F.append(f)
        P.append(p)
        forbid.append([p] + [(-x) % M for x in f[1:]])
    dense = np.zeros((len(F), 15), dtype="<u8")
    for i, f in enumerate(F):
        dense[i, :len(f)] = f
    data[f"F{q}"] = dense
    data[f"P{q}"] = np.asarray(P, dtype="<u8")

    # First mixed pool: one arbitrary order-13 branch plus 14 leaves;
    # or one rooted order-14 star joined to any rooted order-14 half.
    leaf = spans[1].start
    star = children.index((leaf,) * 13)
    assert star in spans[14]
    b = [comb(14,j) * pow(h[1], 14-j, M) * (-1)**j % M for j in range(15)]
    g = [sum(x*h[1+j+t] for t,x in enumerate(b)) % M for j in range(14)]
    w1 = [(g[0]*h[j] - g[j]) % M for j in range(1,14)]
    w2 = [(P[star]*h[j] - sum(F[star][i]*h[i+j] for i in range(1,15))) % M
          for j in range(1,15)]
    def dot(i, w):
        return sum(x*y for x,y in zip(F[i][1:], w, strict=True)) % M
    rows = [dot(i, w1) for i in spans[13]] + [dot(i, w2) for i in spans[14]]
    # Check the two compressed dot products against the rooted recurrence.
    for s, w, fixed in [(13, w1, [leaf]*14), (14, w2, list(children[star]))]:
        for i in (spans[s].start, spans[s].stop-1):
            f = [0,1]
            for j in fixed + [i]:
                f = mul(f, forbid[j])
            assert len(f) == 29 and dot(i,w) == sum(x*h[t] for t,x in enumerate(f[1:],1)) % M
    pilot[q] = rows

np.savez(work / "catalog.npz", **data)
groups = defaultdict(list)
for i, v in enumerate(pilot[3]):
    groups[v].append(i)
tied = [ids for ids in groups.values() if len(ids) > 1]
print("mixed pilot: trees, distinct at 3, tied pairs, pairs still tied at 9:",
      len(pilot[3]), len(groups), sum(comb(len(ids),2) for ids in tied),
      sum(pilot[9][i] == pilot[9][j] for ids in tied for k,i in enumerate(ids) for j in ids[k+1:]))
print("pilot sorted q=3 SHA-256:", sha256(np.asarray(sorted(pilot[3]), dtype="<u8").tobytes()).hexdigest())
print("pilot tie IDs (first index is 0; order-13 branch rows precede order-14 half rows):", tied)
```
