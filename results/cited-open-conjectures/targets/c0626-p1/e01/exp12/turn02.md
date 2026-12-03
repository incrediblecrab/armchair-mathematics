```python
from itertools import product
from functools import reduce
from operator import xor
from collections import Counter
import numpy as np

n, target = 4, 36
subs = [tuple(j for j in range(7) if m >> j & 1) for m in range(128)]
subs = [s for s in subs if reduce(xor, (j+1 for j in s), 0) == 0]

def poly(t, punct):
    p = Counter((len(s), sum(t[j] for j in s) % 4)
                for s in subs if not punct or 6 not in s)
    return tuple(sorted(p.items()))

F, C = {}, {}
for t in product(range(4), repeat=7):
    f = poly(t, False)
    F.setdefault(f, t)
    # Adding u to every cyclic tag preserves sums of length 36.
    # Since 7 is odd, this can normalize the third template's total to 0.
    if sum(t) % 4 == 0:
        C.setdefault((f, poly(t, True)), t)
fs, cs = list(F), list(C)
print("exact full polynomials, normalized full/punctured pairs:", len(fs), len(cs), flush=True)

one = np.zeros((37,4), dtype=np.int64)
one[0,0] = 1

def mul(p, f):
    out = np.zeros_like(p)
    for (d,r), w in f:
        out[d:] += w * np.roll(p[:37-d], r, axis=1)
    return out

powers = {}
for f in fs:
    p = [one]
    for _ in range(9):
        p.append(mul(p[-1], f))
    powers[f] = p

# Contract A^a and B^b against the complementary coefficient in C^(c-1) H.
# All intermediate counts are bounded by 16^10, so int64 is exact.
arrays, indices = {}, {}
for a in range(10):
    ar = np.array([powers[f][a].ravel() for f in (fs if a else fs[:1])])
    ix = np.flatnonzero(ar.any(axis=0))
    arrays[a], indices[a] = np.ascontiguousarray(ar[:,ix]), ix

best = None
for c in range(1,11):
    local = None
    rr = np.array([mul(powers[f][c-1], h) for f,h in cs])
    for a in range((10-c)//2+1):
        b = 10-c-a
        u,v = indices[a][:,None], indices[b][None,:]
        d = target - u//4 - v//4
        r = (-(u%4) - v%4) % 4
        for k, (f,h) in enumerate(cs):
            kernel = np.where(d >= 0, rr[k, np.maximum(d,0), r], 0)
            counts = arrays[a] @ kernel @ arrays[b].T
            i,j = np.unravel_index(counts.argmin(), counts.shape)
            record = (int(counts[i,j]), (a,b,c), (F[fs[i]], F[fs[j]], C[f,h]))
            if local is None or record < local:
                local = record
    print("punctured-template multiplicity", c, "minimum N36", local[0], flush=True)
    if best is None or local < best:
        best = local

value, mult, tags = best
p = one
for i,(t,m) in enumerate(zip(tags,mult)):
    for j in range(m):
        p = mul(p,poly(t,i == 2 and j == 0))
assert int(p[36,0]) == value
print("global exact minimum, multiplicities, tags:", best)
print("length-36 counts by cyclic residue:", p[36].tolist())
print("deleted point: binary vector 7 in one copy of third template")
```
