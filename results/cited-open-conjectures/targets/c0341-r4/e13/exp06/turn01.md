```python
import itertools as it
import numpy as np
from collections import Counter

# Opposite branch pairs are 03,14,25. The seam runs 0-1-2-0.
S = [(0,1),(1,2),(0,2)]
E = [(1,3),(2,3),(0,4),(2,4),(0,5),(1,5),(3,4),(3,5),(4,5)]
L = np.array([1,3,5,7,2], dtype=np.int16)
shape = (5,)*9
length = dict(zip(S, [3,5,5]))
for i,e in enumerate(E):
    length[e] = L.reshape((1,)*i + (5,) + (1,)*(8-i))

# Every simple cycle of a subdivision traverses a simple core cycle.
legal = np.ones(shape, dtype=bool)
cycles = Counter()
for n in range(3,7):
    for p in it.permutations(range(6), n):
        if p[0] != min(p) or p[1] > p[-1]:
            continue
        edges = [tuple(sorted((p[i-1],p[i]))) for i in range(n)]
        if all(e in length for e in edges):
            d = sum(length[e] for e in edges)
            legal &= np.logical_not((d < 13) & (d % 2 == 1))
            cycles[n] += 1
minimal = legal.copy()
for i in range(9):
    a = np.moveaxis(minimal,i,0)
    b = np.moveaxis(legal,i,0)
    a[1:4] &= ~b[:3]
print("core cycles by size", dict(cycles), "labeled sides", legal.size,
      "odd girth 13", int(legal.sum()), "paritywise minimal", int(minimal.sum()), flush=True)

# x,y,z are overlaps on 01,12,20; h is the triple overlap.
# (1-x,2-y,2-z,h,unused) are nonnegative and sum to 1:
# thus the outer seam polytope is a simplex with these five vertices.
vertices = [(0,2,2,0),(1,1,2,0),(1,2,1,0),(1,2,2,1),(1,2,2,0)]
sets = np.array([sum(1<<j for j in c) for c in it.combinations(range(11),5)],
                dtype=np.int32)
pc = np.array([i.bit_count() for i in range(2048)], dtype=np.int32)
# For two 5-sets, overlap 0,1,2,3 permits odd lengths >=1,3,5,7
# respectively. Overlap 4 or 5 permits length 2 and no listed odd length.
digit = np.minimum(pc[np.bitwise_and.outer(sets,sets)],4)
w = [5**(8-i) for i in range(9)]
codes = np.zeros(shape,dtype=np.uint8)

for j,(x,y,z,h) in enumerate(vertices):
    masses = [x+y+z-h-4,5-x-z+h,5-x-y+h,x-h,
              5-y-z+h,z-h,y-h,h]  # seam masks in binary order
    assert min(masses)>=0 and sum(masses)==11
    atoms, pos = [], 0
    for m in masses:
        atoms.append(((1<<m)-1)<<pos)
        pos += m
    seam = [sum(a for s,a in enumerate(atoms) if s>>i&1) for i in range(3)]
    d = [np.minimum(pc[sets & a],4) for a in seam]

    # Enumerate all branch-mask laws with 11 integral unit colors at
    # this seam vertex. For branch 3, one representative per orbit of
    # permutations of colors within each seam atom suffices.
    reps = {}
    for i,a in enumerate(sets.tolist()):
        reps.setdefault(tuple((a & b).bit_count() for b in atoms),i)
    c3 = w[0]*d[1] + w[1]*d[2]
    c4 = w[2]*d[0] + w[3]*d[2]
    c5 = w[4]*d[0] + w[5]*d[1]
    base = c4[:,None] + c5[None,:] + w[8]*digit
    reach = np.zeros(shape,dtype=bool)
    flat = reach.reshape(-1)
    for i in reps.values():
        idx = base + (c3[i]+w[6]*digit[i])[:,None] + (w[7]*digit[i])[None,:]
        flat[idx] = True
    for axis in range(9):
        odd = np.moveaxis(reach,axis,0)[:4]
        np.logical_or.accumulate(odd,axis=0,out=odd)
    codes |= reach.astype(np.uint8) << j
    print("seam vertex", (x,y,z,h), "orbits",len(reps),
          "eligible sides without integral extension", int((legal & ~reach).sum()),
          "minimal without",int((minimal & ~reach).sum()), flush=True)

hist = np.bincount(codes[legal],minlength=32)
mhist = np.bincount(codes[minimal],minlength=32)
print("five-vertex mask : (eligible, minimal)",
      {i:(int(hist[i]),int(mhist[i])) for i in range(32) if hist[i]})
# All length-preserving twists are covered because the second side ranges
# over every labeled vector, including its 0<->1 relabeling.
pairs = [(i,j) for i in range(32) for j in range(i,32)
         if hist[i] and hist[j] and not (i&j)]
print("ordered side pairs with no shared integral seam vertex",
      sum(int(hist[i])*int(hist[j])*(1+(i!=j)) for i,j in pairs))
for i,j in pairs[:20]:
    def example(q):
        loc = np.unravel_index(np.flatnonzero(legal & (codes==q))[0],shape)
        return tuple(int(L[a]) for a in loc)
    print("unresolved masks and example sides",i,j,example(i),example(j))
```
