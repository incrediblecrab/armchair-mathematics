```python
from array import array
from functools import cache
from pathlib import Path
import math, pickle, shutil, tempfile

# Boundary vertices are 0,...,p-1 in order. The marked path is 0,1,2,3,4.
# An edge ij, i<j, is bit j*(j-1)//2+i.
def E(i, j):
    i, j = sorted((i, j))
    return 1 << (j*(j-1)//2 + i)

def translated(graphs, image):
    if list(image) == list(range(len(image))):
        return graphs
    bits = [E(image[i], image[j]) for j in range(len(image)) for i in range(j)]
    chunks = []
    for pos in range(0, len(bits), 8):
        tab = [0]
        for b in bits[pos:pos+8]:
            tab += [v | b for v in tab]
        chunks.append(tab)
    out = array("Q")
    for g in graphs:
        v = 0
        for tab in chunks:
            v |= tab[g & 255]
            g >>= 8
        out.append(v)
    return out

@cache
def disks(n, p):
    if p == 2:
        return (1,) if n == 2 else ()
    root = E(0, p-1)
    out = array("Q")
    # The third corner of the root triangle is interior. Expose it by
    # deleting the root edge; simplicity forbids that edge in the child.
    if n > p:
        out.extend(g | root for g in disks(n, p+1) if not g & root)
    # Otherwise the third corner t splits the remainder into rooted disks.
    for t in range(1, p-1):
        for j in range(n-p+1):
            h = n-p-j
            A, B = disks(t+1+j, t+1), disks(p-t+h, p-t)
            if not A or not B:
                continue
            L = translated(A, [*range(t+1), *range(p, p+j)])
            R = translated(B, [*range(t, p), *range(p+j, n)])
            for a in L:
                z = a | root
                out.extend(z | b for b in R)
    return out

for p in range(3, 12):
    assert len(disks(p, p)) == math.comb(2*(p-2), p-2)//(p-1)

bad = sum(E(i, j) for j in range(5) for i in range(j-1))
required = sum(E(i, i+1) for i in range(4))
catalog = {}
for n in range(6, 12):
    row = []
    for p in range(6, n+1):
        gs = disks(n, p)
        kept = array("Q", (g for g in gs if not g & bad))
        assert all(g & required == required and g.bit_count() == 3*n-p-3 for g in kept)
        assert len(set(kept)) == len(kept)
        catalog[n,p] = kept
        row.append((p, len(gs), len(kept)))
    print("order", n, "(boundary, rooted disks, induced-path sectors):", row)
outdir = Path(tempfile.mkdtemp(prefix="spoke-sector-", dir=".")).resolve()
with (outdir/"catalog.pickle").open("xb") as f:
    pickle.dump(catalog, f)
print("total sectors:", sum(map(len, catalog.values())))
print("catalog directory:", outdir)
print("available compiler:", shutil.which("g++") or shutil.which("clang++"))
```
