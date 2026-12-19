```python
import itertools as it
import math
from collections import Counter
import numpy as np

def perm(s):
    return np.array([int(c, 16) for c in s], dtype=np.uint8)

def gf(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a = (a << 1) ^ (11 if a & 4 else 0)
        b >>= 1
    return c

gens9 = [
    [x ^ 1 for x in range(8)] + [8],
    [gf(2, x) for x in range(8)] + [8],
    [8] + [next(y for y in range(1, 8) if gf(x, y) == 1) for x in range(1, 8)] + [0],
    [gf(x, x) for x in range(8)] + [8],
]
gens = [(0, 1) + tuple(2+x for x in g) for g in gens9]
identity = tuple(range(11))
hs, todo = {identity}, [identity]
while todo:
    h = todo.pop()
    for g in gens:
        f = tuple(g[x] for x in h)
        if f not in hs:
            hs.add(f)
            todo.append(f)
H = np.array(sorted(hs), dtype=np.uint8)
K = np.array([[(pow(3, j, 11)*x + b) % 11 for x in identity]
              for j in range(5) for b in identity], dtype=np.uint8)
assert (len(H), len(K)) == (1512, 55)

slices = [
    (11, '0123456789ab', '0123456789a', ('0123457698a', '0213469587a')),
    (0,  'b123456789a0', '012a6359748', ('012347569a8', '0213465a879')),
    (1,  '0b23456789a1', '012a6359748', ('012347658a9', '0213485796a')),
]
chunks = []
for slot, left, right, packet in slices:
    s, r = perm(left), perm(right)
    for p in map(perm, packet):
        small = r[K[:, p[H]]].reshape(-1, 11)
        ext = np.empty((len(small), 12), dtype=np.uint8)
        ext[:, :11], ext[:, 11] = small, 11
        x = ext[:, s]
        assert np.all(x[:, slot] == 11)
        chunks.append(np.ascontiguousarray(x))
C = np.concatenate(chunks)
del chunks
bit = 1 << np.arange(12, dtype=np.int32)
pop = np.array([x.bit_count() for x in range(4096)], dtype=np.uint8)
def rank(order):
    rem = np.full(len(C), 4095, dtype=np.int32)
    v = np.zeros(len(C), dtype=np.int32)
    parity = np.zeros(len(C), dtype=np.uint8)
    for i, j in enumerate(order[:-1]):
        b = bit[C[:, j]]
        d = pop[rem & (b-1)]
        v = (12-i)*v + d
        parity ^= d & 1
        rem ^= b
    return v, parity

idx, par = rank(list(range(12)))
assert not par.any() and len(np.unique(idx)) == len(C) == 498960
print("distinct even centers:", len(C), flush=True)

# Consecutive ranks 2j,2j+1 have opposite parity, so rank//2 is injective on odd rows.
seen = np.zeros((math.factorial(12)//2+7)//8, dtype=np.uint8)
masks = (1 << np.arange(8)).astype(np.uint8)
for i, j in it.combinations(range(12), 2):
    t = list(range(12))
    t[i], t[j] = t[j], t[i]
    v, par = rank(t)
    assert np.all(par == 1)
    v //= 2
    byte, mask = v >> 3, masks[v & 7]
    assert not np.any(seen[byte] & mask)
    np.bitwise_or.at(seen, byte, mask)
internal = int(pop[seen].sum(dtype=np.int64))
assert internal == 66*len(C)
# For an edge touching a pin, the preimages of 12,...,15 identify the
# edge, after which t*(t*e) recovers e. These signatures exclude T12 too.
signatures = set()
for i, j in it.combinations(range(16), 2):
    if j >= 12:
        t = list(range(16))
        t[i], t[j] = t[j], t[i]
        signatures.add(tuple(t[12:]))
assert len(signatures) == 54 and (12,13,14,15) not in signatures
print("distinct products (inside S12, touching a pin, total):",
      internal, len(signatures)*len(C), internal + len(signatures)*len(C), flush=True)

cols = C.T.astype(np.int32, order='C')
valid = [144*x + 12*y + z for x,y,z in it.permutations(range(12), 3)]
hist = Counter()
for i,j,k in it.combinations(range(12),3):
    f = np.bincount(144*cols[i]+12*cols[j]+cols[k], minlength=1728)[valid]
    a,b = np.unique(f, return_counts=True)
    hist.update(dict(zip(map(int,a), map(int,b))))
assert sum(hist.values()) == 290400
assert sum(a*b for a,b in hist.items()) == 220*len(C)
print("seven-image fibers: histogram (center count, number of fibers):", sorted(hist.items()))
```
