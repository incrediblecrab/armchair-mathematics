```python
import itertools
import math
import numpy as np

# Round capacities down in units of q/8. The 15 rounded capacities are
# in {0,1,2,3} and sum to at least 26, since before rounding they sum to 40.
# Any q=8 witness fitting this box scales back exactly by q/8.
edges = [(i, (i+d) % 5) for i in range(5) for d in (1, 2, 3)]
D = np.zeros((15, 5), dtype=np.int16)
for k, (i, h) in enumerate(edges):
    D[k, i], D[k, h] = -2, 1  # I-2O, so basis counts are 2*((I-2O) mod 4)

def digits(n):
    return np.indices((4,)*n, dtype=np.int16).reshape(n, -1).T.copy()

def contributions(lo, hi):
    z = digits(hi-lo)
    return z.sum(1, dtype=np.int16), (z @ D[lo:hi]) % 4

# One uint64 encodes all 64 choices for the last three capacities.
# Given first-twelve edge counts, their sum and four residues determine
# the fifth residue because sum(I-2O) = -sum(z).
key = np.arange(37*256, dtype=np.int32)
s = key // 256
w = np.array([1, 4, 16, 64], dtype=np.int16)
r4 = ((key[:, None] // w) % 4).astype(np.int16)
r = np.column_stack((r4, (-s-r4.sum(1)) % 4)).astype(np.int16)
ls, lr = contributions(12, 15)
total = s[:, None] + ls
basis = 2 * ((r[:, None, :] + lr) % 4).sum(2)
good = ((total+basis == 40) & np.isin(total, [8, 16, 24, 32])).reshape(-1, 4, 4, 4)
for axis in (1, 2, 3):
    np.logical_or.accumulate(good, axis=axis, out=good)
lookup = np.packbits(good.reshape(-1, 64), axis=1, bitorder="little").view("<u8").ravel()
del good, basis, total

# Exhaust all 4^15 capacity boxes, closing feasible edge counts upward
# by bitwise OR. Stream the first two axes to keep memory bounded.
f_s, f_r = contributions(0, 4)
h_s, h_r = contributions(4, 12)
suffix_masks = [sum(1 << i for i,v in enumerate(ls) if v == n) for n in range(10)]
threshold_masks = np.array([sum(m for n,m in enumerate(suffix_masks) if p+n >= 26)
                            for p in range(37)], dtype=np.uint64)
pop = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)
prev = [None]*4
max_bad, failures, worst = -1, 0, None
for a, b in itertools.product(range(4), repeat=2):
    block = np.empty((16, len(h_s)), dtype=np.uint64)
    ps = np.empty(block.shape, dtype=np.int16)
    for c in range(16):
        ix = (4*a+b)*16+c
        ps[c] = f_s[ix]+h_s
        code = (((f_r[ix, :4]+h_r[:, :4]) % 4) @ w).astype(np.int32)
        block[c] = lookup[ps[c].astype(np.int32)*256+code]
    cube = block.reshape((4,)*10)
    for axis in range(10):
        v = np.moveaxis(cube, axis, 0)
        for t in (1, 2, 3):
            v[t] |= v[t-1]
    if a:
        block |= prev[b]
    if b:
        block |= prev[b-1]
    prev[b] = block
    missing = ~block
    failures += int(pop[(missing & threshold_masks[ps]).view(np.uint8)].sum())
    for n, mask in enumerate(suffix_masks):
        hit = (missing & np.uint64(mask)) != 0
        if not hit.any():
            continue
        p = int(ps[hit].max())
        if p+n > max_bad:
            max_bad = p+n
            row, col = np.unravel_index(np.argmax(hit & (ps == p)), ps.shape)
            bits = int(missing[row, col]) & mask
            last = (bits & -bits).bit_length()-1
            worst = (a,b) + tuple(map(int, np.unravel_index(row, (4,)*2))) + tuple(map(int, np.unravel_index(col, (4,)*8))) + tuple(map(int, np.unravel_index(last, (4,)*3)))

dist = [1]
for _ in range(15):
    dist = np.convolve(dist, [1,1,1,1]).tolist()
print("boxes checked:", 4**15, "boxes with sum >=26:", sum(dist[26:]))
print("boxes with sum >=26 missing all four layers:", failures)
print("maximum sum of a missing box:", max_bad, "example:", worst, flush=True)

# Independent direct enumeration on the reported extremal box.
if worst is not None and math.prod(x+1 for x in worst) <= 2_000_000:
    nw = [0]*4
    for z in itertools.product(*(range(x+1) for x in worst)):
        e = sum(z)
        if e not in (8,16,24,32):
            continue
        residue = (np.array(z, dtype=np.int16) @ D) % 4
        if e + 2*int(residue.sum()) == 40:
            nw[e//8-1] += 1
    print("direct numbers of feasible edge tables in that box, j=1..4:", nw)
```
