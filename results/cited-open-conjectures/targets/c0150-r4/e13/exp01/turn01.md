```python
from pathlib import Path
from collections import Counter
from math import comb, prod
from tempfile import mkdtemp
import shutil
import numpy as np

M = 2**61 - 1
qs = (3, 9)
H = {}
for q in qs:
    factors = [(1 - pow(q, j, M)) % M for j in range(1, 30)]
    d = prod(factors) % M
    print(f"D29({q}) mod M = {d}", flush=True)
    assert d != 0
    H[q] = [None] + [pow(x, -1, M) for x in factors]

# A branch ID indexes its tuple of child IDs; IDs are grouped by order.
children, size = [], []
start, end = [0] * 15, [0] * 15
Q = {q: [] for q in qs}

def forests(rem, lo, cap):
    if rem == 0:
        yield ()
        return
    if rem <= cap:
        for i in range(max(lo, start[rem]), end[rem]):
            yield (i,)
    for i in range(lo, end[min(cap, rem // 2)]):
        for rest in forests(rem - size[i], i, cap):
            yield (i,) + rest

def product_poly(ids, q):
    a = [1]
    for i in ids:
        b = Q[q][i]
        out = [0] * (len(a) + len(b) - 1)
        for k, x in enumerate(a):
            for j, y in enumerate(b):
                out[k+j] += x*y
        a = [x % M for x in out]
    return a

def root_value(a, q):
    return sum(x * H[q][i+1] for i, x in enumerate(a)) % M

for s in range(1, 15):
    start[s] = len(size)
    for ids in forests(s-1, 0, s-1):
        for q in qs:
            a = product_poly(ids, q)
            assert len(a) == s
            # F(z)=z*a(z); Q(z)=P-F(z) is the factor used by the parent.
            Q[q].append([root_value(a, q)] + [(-x) % M for x in a])
        children.append(ids)
        size.append(s)
    end[s] = len(size)

counts = [b-a for a, b in zip(start, end)]
assert counts[1:] == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]
print("Rooted counts:", counts[1:])

def profiles(rem, lo=1):
    if not rem:
        yield ()
    for s in range(lo, min(rem, 14)+1):
        for rest in profiles(rem-s, s):
            yield (s,) + rest

bymax = Counter()
nprofiles = 0
for p in profiles(28):
    bymax[p[-1]] += prod(comb(counts[s]+k-1, k) for s,k in Counter(p).items())
    nprofiles += 1
assert sum(bymax.values()) == 5469566585
print("Profiles:", nprofiles, "trees by largest branch:", sorted(bymax.items()))

# First pooled comparison: every profile with largest branch <= 4, plus
# three complete profiles containing one order-14 branch.
seen, repeats = {}, []
def record(ids, value):
    if value in seen:
        other = seen[value]
        v9 = [root_value(product_poly(t, 9), 9) for t in (other, ids)]
        repeats.append((value, other, ids, *v9))
    else:
        seen[value] = ids

for ids in forests(28, 0, 4):
    record(ids, root_value(product_poly(ids, 3), 3))
for k in range(3):
    prefix = (0,) * (14-2*k) + (1,) * k
    a = product_poly(prefix, 3)
    w = [sum(x*H[3][i+j+1] for i,x in enumerate(a)) % M for j in range(15)]
    for i in range(start[14], end[14]):
        value = sum(x*y for x,y in zip(w, Q[3][i])) % M
        if i in (start[14], end[14]-1):
            assert value == root_value(product_poly(prefix+(i,), 3), 3)
        record(prefix+(i,), value)
assert len(seen) + len(repeats) == sum(bymax[s] for s in range(1,5)) + 3*counts[14]
print("Pilot trees, distinct residues at 3, ties:", len(seen)+len(repeats), len(seen), repeats)

work = Path(mkdtemp(prefix="ps29-", dir="."))
flat = [i for t in children for i in t]
arrays = dict(start=np.array(start, dtype="<i4"), end=np.array(end, dtype="<i4"),
              offsets=np.array([0] + list(np.cumsum([len(t) for t in children])), dtype="<i4"),
              children=np.array(flat, dtype="<i4"))
for q in qs:
    table = np.zeros((len(size), 15), dtype="<u8")
    for i, row in enumerate(Q[q]):
        table[i, :len(row)] = row
    arrays["Q"+str(q)] = table
np.savez(work/"branches.npz", **arrays)
print("Branch cache:", work.name, "free disk GiB:", shutil.disk_usage(work).free // 2**30,
      "C++ compiler:", shutil.which("c++"))
```
