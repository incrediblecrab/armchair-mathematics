```python
from itertools import product, permutations, combinations
import numpy as np

W = np.array([w for w in product(range(4), repeat=8)
              if all(w[i] != w[i-1] for i in range(8))], dtype=np.uint8)
assert len(W) == 6564
p, q = np.roll(W, 1, axis=1), np.roll(W, -1, axis=1)
e = np.where(p == q, p, 6-W-p-q)
sig = 4*W + e
def pack(v):
    return int.from_bytes(np.packbits(v, bitorder="little").tobytes(), "little")
M = [[pack((W[:,i] != a) & (W[:,i] != b) & (e[:,i] != a))
      for a in range(4) for b in range(4)] for i in range(8)]
D = [tuple((a+d*i)%8 for i in range(8)) for a in range(8) for d in (-1,1)]
U = tuple(range(8))
def complement(F):
    return tuple(i for i in U if i not in F)

# Three free octagons between alternating ends with disjoint palettes.
# For the free octagon nearest the left end, F lists its four ports
# going to the middle octagon, in middle-port order. At its other
# ports the external colours are bits t, or their simultaneous flip:
# either orientation of the alternating exterior word is available.
profiles = []
desc = []
for F in permutations(U, 4):
    if F != min(tuple(g[i] for i in F) for g in D):
        continue
    L = complement(F)
    eligible = (W[:,L] >= 2).all(axis=1)
    ext = e[eligible][:,L]
    v = sig[eligible][:,F].astype(np.int32)
    key = v @ np.array([1,16,256,4096], dtype=np.int32)
    for tail in product(range(2),repeat=3):
        t = np.array((0,)+tail, dtype=np.uint8)
        ok = (ext != t).all(axis=1) | (ext != 1-t).all(axis=1)
        profiles.append(tuple(map(int, np.unique(key[ok]))))
        desc.append((F,tuple(map(int,t))))
assert len(profiles) == 840
keys = sorted(set().union(*map(set,profiles)))
# Changing 0,1 to 2,3 and vice versa xors each four-bit signature by 10.
assert all(((4*a+b)^10) == 4*(a^2)+(b^2) for a,b in product(range(4),repeat=2))
def center_masks(ports, flip):
    a,b,c,d = (M[i] for i in ports)
    masks = {}
    for k in keys:
        h = k ^ (0xaaaa if flip else 0)
        masks[k] = a[h&15] & b[(h>>4)&15] & c[(h>>8)&15] & d[h>>12]
    out = []
    for group in profiles:
        m = 0
        for k in group:
            m |= masks[k]
        out.append(m)
    return out

print("Side profiles:",len(profiles),"distinct outgoing signatures:",len(keys),flush=True)
for L in combinations(U,4):
    if L != min(tuple(sorted(g[i] for i in L)) for g in D):
        continue
    R = complement(L)
    left, right = center_masks(L,False), center_masks(R,True)
    # Exact Boolean product through the middle word, with actual labels.
    # Grouping identical masks only saves repeated intersections.
    def group(ms):
        d = {}
        for i,m in enumerate(ms):
            if m not in d:
                d[m] = [i,0]
            d[m][1] += 1
        return d
    la,rb = group(left),group(right)
    failures = 0
    worst = 6565
    example = None
    for a,(i,na) in la.items():
        for b,(j,nb) in rb.items():
            n = (a & b).bit_count()
            if not n:
                failures += na*nb
            if n < worst:
                worst,example = n,(desc[i],desc[j])
    print("middle left ports",L,"failed pairs",failures,"/",840**2,
          "minimum feasible middle words",worst,
          "minimizer",example if not worst else "-",flush=True)
```
