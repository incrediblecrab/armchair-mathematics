```python
import itertools
from collections import Counter
import numpy as np

u = np.ones(5, dtype=np.int16)
e = np.eye(5, dtype=np.int16)
p = [u] + [e[i] + e[(i+1) % 5] for i in range(5)]
G = np.array([g for a in p for g in (a, u-a)] + [e[0]])
A = (1, 3, 5)
B = (0, 2, 4)
W = 2*np.array(p)-u
assert np.array_equal(W[list(A)].sum(axis=0), 2*e[0]-u)
assert not W.sum(axis=0).any()

good = np.zeros((4,)*13, dtype=bool)
flat = good.ravel()
for start in range(0, 4**12, 65536):
    j = np.arange(start, start+65536, dtype=np.int64)
    x = ((j[:, None] >> (2*np.arange(11, -1, -1))) & 3).astype(np.int16)
    s = 20-x.sum(axis=1)
    keep = (s >= 0) & (s <= 3)
    x, j, s = x[keep], j[keep], s[keep]
    keep = ((x @ G[:12]+s[:, None]*G[12]) % 4 == 0).all(axis=1)
    flat[4*j[keep]+s[keep]] = True
for i in range(13):
    np.logical_or.accumulate(good, axis=i, out=good)
maxbad = ~good
for i in range(13):
    maxbad[(slice(None),)*i+(slice(0, -1),)] &= good[(slice(None),)*i+(slice(1, None),)]

boxes = []
for off in range(0, flat.size, 262144):
    z = off + np.flatnonzero(maxbad.ravel()[off:off+262144])
    x = ((z[:, None] >> (2*np.arange(12, -1, -1))) & 3)
    boxes.extend(tuple(map(int, row)) for row in x[x.sum(axis=1) >= 28])
del maxbad, flat, good

def witness(q, m):
    # For differences d_j = plus_j-minus_j choose d_j+s*1_A = t mod q.
    # Check every returned multiplicity vector directly against G.
    for s in range(m[12]+1):
        for t in range(q):
            opts = []
            for j in range(6):
                r = (t-s*(j in A)) % q
                opts.append([d for d in (r, r-q) if -m[2*j+1] <= d <= m[2*j]])
            for ds in itertools.product(*opts):
                if sum((d+s*(j in A)-t)//q for j,d in enumerate(ds)) % 2 != 1:
                    continue
                x = [v for d in ds for v in (max(0,d), max(0,-d))] + [s]
                rem = 5*q-sum(x)
                if rem < 0 or rem % 2:
                    continue
                for j in range(6):
                    a = min(rem//2, m[2*j]-x[2*j], m[2*j+1]-x[2*j+1])
                    x[2*j] += a
                    x[2*j+1] += a
                    rem -= 2*a
                if rem == 0:
                    assert sum(x) == 5*q and all(0 <= z <= b for z,b in zip(x,m))
                    assert not (np.array(x) @ G % q).any()
                    return tuple(x)
    return None

print("relevant maximal coarse boxes", sorted(Counter(map(sum, boxes)).items()))
print("q=8: largest possible length inside any such box", max(2*(sum(b)+13)-13 for b in boxes), "target", 75)
# For sum(b)=28 and q=4D, the upper corner is D*(b+1)-1.
# At target length the sum of deficits from that corner is D-8.
# Outside a largest-deficit coordinate the deficit is at most (D-8)/2.
# Hence the true caps dominate D/2 times the tested exponent-8 caps.
stats = Counter()
misses = []
for b in boxes:
    if sum(b) != 28:
        continue
    if witness(8, tuple(2*z for z in b)):
        stats["unrefined boxes covered"] += 1
        continue
    stats["unrefined boxes needing split"] += 1
    for j in range(13):
        m = tuple(2*z+int(i != j) for i,z in enumerate(b))
        if witness(8,m):
            stats["split cells covered"] += 1
        else:
            stats["split cells unresolved"] += 1
            misses.append((b,j))
print("sum-28 uniform certificates:", dict(stats))
print("unresolved examples:", misses[:4])
# Sum-30 boxes should each have one low entire pair and a low singleton.
print("sum-30 deficient indices:", [[i for i,z in enumerate(b) if z != 3] for b in boxes if sum(b)==30])
```
