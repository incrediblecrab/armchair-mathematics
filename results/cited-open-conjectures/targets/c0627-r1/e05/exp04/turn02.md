```python
import itertools as it
import numpy as np
from collections import Counter
from functools import lru_cache

basis = [1, 2, 4, 8, 16]
V = [v for v in range(32) if v not in basis]
bits = np.array([[(v >> j) & 1 for j in range(5)] for v in range(32)], dtype=np.int16)
perms = list(it.permutations(range(5)))
act = np.array([[1 << V.index(sum(((v >> j) & 1) << p[j] for j in range(5)))
                 for v in V] for p in perms], dtype=np.int32)

# Exact empty-mask test: each half has five counts in [0,3].
# Bit 1024*(l-5)+a on the left matches bit 1024*(15-l')-group-a'
# on the right iff l+l'=20 and their coordinate sums cancel modulo 4.
Y = np.array(list(it.product(range(4), repeat=5)), dtype=np.int32)
length = Y.sum(1)
Y, length = Y[length >= 5], length[length >= 5]
packedV = np.array([sum(((v >> j) & 1) << (4*j) for j in range(5)) for v in V],
                   dtype=np.int32)
powers = np.arange(1 << 20, dtype=np.int32)
compress = sum(((powers >> (4*j)) & 3) << (2*j) for j in range(5)).astype(np.int16)
a = np.arange(1024)
neg = sum(((-(a >> (2*j))) & 3) << (2*j) for j in range(5)).astype(np.int16)
@lru_cache(None)
def half(ix, right):
    s = compress[Y @ packedV[list(ix)]]
    ix1 = (15-length)*1024 + neg[s] if right else (length-5)*1024 + s
    table = np.zeros(11*1024, np.uint8)
    table[ix1] = 1
    return int.from_bytes(np.packbits(table, bitorder='little').tobytes(), 'little')

def indices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

seen = np.zeros(1 << 27, dtype=np.bool_)
m = (1 << 10)-1
nrep = nlab = 0
residual = []
while m < 1 << 27:
    if not seen[m]:
        ix = tuple(indices(m))
        orb = act[:,ix].sum(axis=1)
        seen[orb] = True
        nrep += 1
        if not (half(ix[:5],False) & half(ix[5:],True)):
            w = len(set(orb.tolist()))
            residual.append((m,w))
            nlab += w
    b = m & -m
    v = m+b
    m = v | (((m^v) >> 2)//b)
print("q8 total supports, orbits, empty-mask-failing supports and orbits:",
      int(seen.sum()), nrep, nlab, len(residual), flush=True)
half.cache_clear()
del seen, powers, compress

# J, the odd singleton mask, is necessarily the bitwise XOR of the odd heavy vertices.
E = np.array([[(u >> i)&1 for i in range(10)] for u in range(1024)], dtype=np.int16)
Esz = E.sum(axis=1)
def mask_table(m):
    hv = [V[i] for i in indices(m)]
    G = bits[hv]
    dp = np.zeros((21,) + (4,)*5, dtype=bool)
    dp[(0,)*6] = True
    for g in G:
        for w in (1,2):
            dp[w:] |= np.roll(dp[:-w], tuple(w*g), axis=(1,2,3,4,5))
    assert not dp[(20,0,0,0,0,0)]
    s = E @ G
    J = s % 2
    size = Esz + J.sum(axis=1)
    us = np.flatnonzero(size % 2 == 0)
    L = ((40-size[us])//2).astype(int)
    target = (-(s[us]+J[us])[:,None,:]//2 - 2*bits[None,:,:]) % 4
    good = dp[(L[:,None],) + tuple(target.transpose(2,0,1))]
    return us, J[us], good

nhist, ohist = Counter(), Counter()
unresolved = []
example = None
for m,w in residual:
    us, J, good = mask_table(m)
    assert us[0] == 0 and not good[0,0]
    universal = np.flatnonzero(good.all(axis=1) & (us != 0))
    n = len(universal)
    nhist[n] += w
    ohist[n] += 1
    if not n:
        unresolved.append((m,w))
    elif example is None:
        z = min(universal, key=lambda a:(int(us[a]).bit_count()+int(J[a].sum()),int(us[a])))
        example = ([V[i] for i in indices(m)], int(us[z]), J[z].tolist(), int(n))
print("universal-mask count : (orbit count, labeled support count):",
      {n:(ohist[n],nhist[n]) for n in sorted(nhist)})
print("example: heavy vertices, odd heavy mask, odd singleton bits, number of universal masks:",example)
print("remaining orbit reps as (27-bit mask in ascending nonbasis order, orbit size):",unresolved)
```
