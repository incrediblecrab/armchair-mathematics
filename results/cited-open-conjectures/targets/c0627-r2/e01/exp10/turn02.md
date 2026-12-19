```python
import itertools
from math import comb, prod
import numpy as np

# Which individual layers already suffice after rounding to units of q/8?
edges = [(i, (i+d) % 5) for i in range(5) for d in (1, 2, 3)]
D = np.zeros((15, 5), dtype=np.int16)
for k, (i, h) in enumerate(edges):
    D[k, i], D[k, h] = -2, 1

def parts(a, b):
    z = np.indices((4,)*(b-a), dtype=np.int16).reshape(b-a, -1).T
    return z.sum(1, dtype=np.int16), (z @ D[a:b]) % 4

fs, fr = parts(0, 4)
hs, hr = parts(4, 12)
ls, lr = parts(12, 15)
w = np.array([1, 4, 16, 64], dtype=np.int16)
key = np.arange(37*256, dtype=np.int32)
s = key // 256
r4 = (key[:, None] // w) % 4
r = np.column_stack((r4, (-s-r4.sum(1)) % 4)).astype(np.int16)
e = s[:, None] + ls
b = 2*((r[:, None, :] + lr) % 4).sum(2)
suffix = [sum(1 << i for i in range(64) if ls[i] == n) for n in range(10)]
atleast26 = np.array([sum(v for n,v in enumerate(suffix) if n+p >= 26)
                       for p in range(37)], dtype=np.uint64)
pop = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)

for j in (2, 3):
    good = ((e == 8*j) & (e+b == 40)).reshape(-1,4,4,4)
    for ax in (1,2,3):
        np.logical_or.accumulate(good, axis=ax, out=good)
    lookup = np.packbits(good.reshape(-1,64), axis=1, bitorder="little").view("<u8").ravel()
    prev = [None]*4
    maxbad = -1
    nbad = 0
    worst = None
    for a,h in itertools.product(range(4), repeat=2):
        ps = fs[(4*a+h)*16:(4*a+h+1)*16, None] + hs
        masks = np.empty(ps.shape, dtype=np.uint64)
        for t in range(16):
            code = (((fr[(4*a+h)*16+t,:4]+hr[:,:4]) % 4) @ w).astype(np.int32)
            masks[t] = lookup[ps[t].astype(np.int32)*256+code]
        cube = masks.reshape((4,)*10)
        for ax in range(10):
            v = np.moveaxis(cube, ax, 0)
            for x in (1,2,3):
                v[x] |= v[x-1]
        if a:
            masks |= prev[h]
        if h:
            masks |= prev[h-1]
        prev[h] = masks
        miss = ~masks
        nbad += int(pop[(miss & atleast26[ps]).view(np.uint8)].sum())
        for n in reversed(range(10)):
            hit = ((miss & np.uint64(suffix[n])) != 0) & (ps+n > maxbad)
            if hit.any():
                p = int(ps[hit].max())
                row,col = np.unravel_index(np.argmax(hit & (ps == p)), ps.shape)
                bits = int(miss[row,col]) & suffix[n]
                ix = (bits & -bits).bit_length()-1
                worst = (a,h) + tuple(map(int,np.unravel_index(row,(4,)*2))) + tuple(map(int,np.unravel_index(col,(4,)*8))) + tuple(map(int,np.unravel_index(ix,(4,)*3)))
                maxbad = p+n
    print("j =",j,"uncovered boxes of sum >=26:",nbad,"max uncovered sum:",maxbad,"example:",worst,flush=True)
    del prev, masks, cube, v, miss

# Independent indexed DP on an actual q=8 sequence, with nonzero lower-layer sum.
m = [0,1,3] + [3]*12
A = np.zeros((41,4,4,4,4,4), dtype=np.int64)
A[0,0,0,0,0,0] = 1
for (i,h),c in zip(edges,m):
    for _ in range(c):
        A[1:] += np.roll(A[:-1], shift=(-2,1), axis=(1+i,1+h))
# A never overflows: the entire edge layer has only 2^40 indexed subsets.
counts = []
for j in range(6):
    n = 0
    for x in itertools.product(range(4),repeat=5):
        if 8*j + 2*sum(x) == 40:
            n += int(A[(8*j,)+x]) * prod(comb(7,2*t) for t in x)
    counts.append(n)
print("q=8 capacities:",m,"lower-layer group sum:",((-2*np.array(m) @ D) % 8).tolist())
print("exact indexed zero sums for j=0..5:",counts,"N_40:",sum(counts))
```
