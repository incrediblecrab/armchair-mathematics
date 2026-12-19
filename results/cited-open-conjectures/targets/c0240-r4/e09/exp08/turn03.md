```python
import numpy as np
from collections import Counter

def submasks(m):
    v = [m]
    while v[-1]:
        v.append((v[-1] - 1) & m)
    return np.array(v[::-1], dtype=np.int32)

def key(x):
    a = x & 127
    return x ^ (a << 7) ^ (a << 14)

n = 21
allbits = (1 << n) - 1
points = [(i,j) for i in (2,4) for j in range(3)] + [(5,0),(5,1),(6,0)]
blocks = [sum(1 << ((i+s)%7 + 7*((j+t)%3)) for i,j in points)
          for s in range(7) for t in range(3)]
B = blocks[0]
D = [allbits ^ b for b in blocks]
W = np.zeros(1 << n, dtype=np.int32)
for k,d in enumerate(D):
    W[submasks(d)] |= 1 << k
good = (W[key(np.arange(1 << n, dtype=np.int32))] != 0).reshape(-1,128)
assert good.sum() == 62322

# Identify the unrestricted pool of a complete cube, not just its neighbors
# in one principal family. XOR translation lets the cube be centered at zero.
p = np.arange(1 << 14, dtype=np.int32)[:,None]
a = np.arange(128, dtype=np.int32)
free = 127 ^ sum(1 << i for i in (2,4,5,6))
common = np.logical_and.reduce([good[:, a ^ u] for u in submasks(free)])
raw = key((p << 7) | a)
union3 = ((raw & blocks[0]) == 0) | ((raw & blocks[1]) == 0) | ((raw & blocks[2]) == 0)
print("cube unrestricted pool, three-principal union, symmetric difference:",
      int(common.sum()), int(union3.sum()), int((common ^ union3).sum()))

# Bound unrestricted packings, including arbitrarily punctured templates.
# After coordinate compression toward 1, any agreeing family yields an
# intersecting up-family of equal size. Its holes have pairwise compatible
# unions: W[X] & W[Y] != 0, including X=Y.
holes = np.flatnonzero(W)
types, first, freq = np.unique(W[holes], return_index=True, return_counts=True)
mult = np.array([int(t).bit_count() for t in types])
print("eligible holes by witness multiplicity:",
      {int(m): int(freq[mult == m].sum()) for m in sorted(set(mult))})

# Use one anchor with minimum witness multiplicity m. Group candidates by
# their exact witness sets; freq counts distinct words, not just types.
# For m=2, also check the matching bound on both exclusive sides:
# split the common block C by complementary subsets, and biject the
# nonempty subsets of D_i\C to those of D_j\C by increasing bit position.
pairs = Counter()
summary = {}
survivors = []
for m in sorted(set(mult)):
    m = int(m)
    eligible = mult >= m
    T, F = types[eligible], freq[eligible]
    best, worst_anchor, alive = -1, None, 0
    for idx in np.flatnonzero(mult == m):
        w = int(types[idx])
        x = int(holes[first[idx]])
        pool = int(F[(T & w) != 0].sum())
        if m == 1:
            assert pool == 4096
        if m == 2:
            i,j = [k for k in range(21) if w >> k & 1]
            c = D[i] & D[j]
            u, v = submasks(D[i] ^ c)[1:], submasks(D[j] ^ c)[1:]
            assert (x & ~c) == 0 and len(u) == len(v)
            # Every matched pair has union c|u|v regardless of the split of c.
            assert np.all(W[c | u | v] == 0)
            shared = 1 << c.bit_count()
            assert shared * (1 + len(u)) == 4096
            pairs[(shared, len(u))] += 1
        if pool > best:
            best, worst_anchor = pool, x
        if m >= 3 and pool >= 4097:
            alive += 1
            survivors.append((pool, m, x, w))
    summary[m] = (int((mult == m).sum()), best, worst_anchor, alive)
print("two-witness matching certificates {(shared words, matched cosets): types}:",
      dict(sorted(pairs.items())))
print("minimum multiplicity: (anchor types, max distinct-word pool, attaining hole, types still live)")
for m,row in summary.items():
    print(m, row)
print("largest surviving unrestricted pools (pool,m,raw hole,witness mask):",
      sorted(survivors, reverse=True)[:12])

# Compress the attaining baseline itself and recover its minimal intersections.
family = np.zeros(1 << n, dtype=bool)
family[submasks(allbits ^ B)] = True
for i in range(n):
    v = family.reshape(-1,2,1 << i)
    lo, hi = v[:,0,:].copy(), v[:,1,:].copy()
    v[:,0,:], v[:,1,:] = lo & hi, lo | hi
words = np.flatnonzero(family)
minimal = np.ones(len(words), dtype=bool)
for i in range(n):
    minimal &= ((words & (1 << i)) == 0) | ~family[words ^ (1 << i)]
mins = words[minimal].tolist()
witnesses = [(x,y,next(k for k,b in enumerate(blocks) if (x & y & b) == b))
             for i,x in enumerate(mins) for y in mins[i:]]
print("compressed baseline count, minimal words, pair witnesses (shift index=3*s+t):",
      len(words), mins, witnesses)
print("B in Z/21 under k -> (k mod 7,k mod 3):",
      [k for k in range(21) if (k%7,k%3) in points])
```
