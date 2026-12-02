```python
from itertools import product
import numpy as np

# Independent of SAT: bit k denotes residue 2k in the even mask
# and residue 2k+1 in the odd mask. Include repeated generators.
edges = set()
for x, y, z in product(range(32), repeat=3):
    cube = {v % 32 for v in (x, y, z, x+y, x+z, y+z, x+y+z)}
    e = sum(1 << (v//2) for v in cube if v % 2 == 0)
    o = sum(1 << (v//2) for v in cube if v % 2 == 1)
    edges.add((e, o))
even, odd = np.array(sorted(edges), dtype=np.uint16).T
M = 1 << 16
weight = np.fromiter((i.bit_count() for i in range(M)), dtype=np.int16)

def upward(seeds):
    # Mark exactly the 16-bit masks containing at least one seed.
    marked = np.zeros(M, dtype=bool)
    marked[seeds] = True
    for bit in range(16):
        h = 1 << bit
        v = marked.reshape(-1, 2*h)
        v[:, h:] |= v[:, :h]
    return marked

good_even = ~upward(even[odd == 0])
counts = {19: 0, 20: 0}
print("distinct cube masks:", len(edges))
for k in range(9, 17):
    cores = np.flatnonzero(good_even & (weight == k))
    if not len(cores):
        print("no even cores of size", k)
        continue
    best, multiplicity, example = -1, 0, None
    for core in cores:
        # A cube whose even vertices are present forbids every odd
        # mask containing its odd vertices. This tests all cubes.
        available = ~upward(odd[(even & int(core)) == int(core)])
        hist = np.bincount(weight[available], minlength=17)
        for size in counts:
            counts[size] += int(hist[size-k])
        b = int(np.flatnonzero(hist)[-1])
        if b > best:
            best, multiplicity = b, 0
            om = int(np.flatnonzero(available & (weight == b))[0])
            example = [v for v in range(32)
                       if ((om if v % 2 else int(core)) >> (v//2)) & 1]
        if b == best:
            multiplicity += int(hist[b])
    S = set(example)
    C = sum(all(v % 32 in S for v in (x+y, x+z, y+z, x+y+z))
            for x, y, z in product(S, repeat=3))
    assert C == 0 and len(S) == k + best
    print("even size", k, "labeled cores", len(cores),
          "max total size", k+best, "labeled maximizers", multiplicity,
          "example", example, "ordered cube count", C)
print("labeled quotient seeds with at least nine evens:", counts)
```
