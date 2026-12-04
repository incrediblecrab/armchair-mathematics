```python
from functools import cache
from itertools import product
from pathlib import Path
import tempfile
import numpy as np

work = Path(tempfile.mkdtemp(prefix="three_sector_"))
def edge(i, j):
    i, j = sorted((i, j))
    return 1 << (j * (j - 1) // 2 + i)

@cache
def relabel(g, labels):
    return sum(edge(labels[i], labels[j])
               for j in range(len(labels)) for i in range(j) if g & edge(i, j))

@cache
def disks(b, t):
    # Boundary 0,...,b-1 is fixed in order. Peel the triangle at (0,b-1).
    if b == 2:
        return (edge(0, 1),) if t == 0 else ()
    root = edge(0, b - 1)
    out = []
    if t:
        # The exposed interior vertex gets label b. An existing root chord
        # would give a parallel edge when the peeled triangle is restored.
        out.extend(g | root for g in disks(b + 1, t - 1) if not g & root)
    for k in range(1, b - 1):
        for u in range(t + 1):
            L = tuple(range(k + 1)) + tuple(range(b, b + u))
            R = tuple(range(k, b)) + tuple(range(b + u, b + t))
            left = [relabel(g, L) for g in disks(k + 1, u)]
            right = [relabel(g, R) for g in disks(b - k, t - u)]
            out.extend(x | y | root for x in left for y in right)
    assert len(out) == len(set(out))
    assert all(g.bit_count() == 2*b + 3*t - 3 for g in out)
    return tuple(out)

rows = [(b, t, g) for b in (5, 6, 7) for t in range(4) for g in disks(b, t)]
np.save(work / "sectors.npy", np.array(rows, dtype=np.uint64))
print("data:", work / "sectors.npy")
for b in (5, 6, 7):
    print("arc length", b-4, "counts by interior count:", [len(disks(b,t)) for t in range(4)])

# A non-path edge can be duplicated across a seam only if it joins c to
# that seam's endpoint. Count the words that glue as simple plane disks.
flags = [(int(bool(g & edge(0,2))), int(bool(g & edge(0,b-2)))) for b,t,g in rows]
freq = {p: flags.count(p) for p in product(range(2),repeat=2)}
simple_words = sum(freq[p]*freq[q]*freq[r] for p,q,r in product(freq,repeat=3)
                   if not (p[1]*q[0] or q[1]*r[0] or r[1]*p[0]))
print("chord flags (left,right):", freq, "simple ordered triples:", simple_words)

# Independent baseline: check every map with c fixed to zero, on every
# simple ordered triple of pentagons with no interior vertices.
X = np.array([(0,)+s for s in product(range(4),repeat=6)], dtype=np.uint8)
P = disks(5,0)
def seam(i):
    return (1 + 2*(i%3), 2 + 2*(i%3))
maps = [(0,*seam(i),*reversed(seam(i+1))) for i in range(3)]
counts = []
for ids in product(range(len(P)),repeat=3):
    parts = [relabel(P[k], maps[i]) for i,k in enumerate(ids)]
    g = parts[0] | parts[1] | parts[2]
    if g.bit_count() != 3*7-6:
        continue
    ok = np.ones(len(X),dtype=bool)
    for v in range(7):
        N = [w for w in range(7) if w != v and g & edge(v,w)]
        mask = np.bitwise_or.reduce(1 << X[:,N],axis=1)
        ok &= np.array([s.bit_count() >= min(3,len(N)) for s in range(16)])[mask]
    counts.append(int(ok.sum()))
print("baseline simple triples:", len(counts), "UNSAT:", counts.count(0),
      "min/max labeled maps with c=0:", (min(counts),max(counts)))
```
