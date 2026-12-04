```python
from itertools import product
from math import comb, prod
import numpy as np

rows = list(product(range(3), repeat=4))
weights = np.array([sum(row) for row in rows])
pairweights = (weights[:, None] + weights[None, :]).ravel()
groups = [np.flatnonzero(pairweights == w) for w in range(17)]
local = []
for bit in (0, 1):
    mats = []
    for row in rows:
        M = np.zeros((3, 3, 9), dtype=np.int64)
        for x in product(*(range(v + 1) for v in row)):
            a, b, c, d = x
            incoming = (-bit - a + b - c - d) % 3
            outgoing = (c - d) % 3
            M[incoming, outgoing, sum(x)] += prod(comb(v, u) for v, u in zip(row, x))
        mats.append(M)
    local.append(np.array(mats))

# Boolean polynomial multiplication: bit i means a positive indexed coefficient.
cv = np.zeros((512, 512), dtype=np.uint32)
nums = np.arange(512, dtype=np.uint32)
for m in range(1, 512):
    cv[m] = cv[m & (m-1)] | (nums << ((m & -m).bit_length()-1))
rev = np.zeros(1 << 17, dtype=np.uint32)
nums = np.arange(len(rev), dtype=np.uint32)
for i in range(17):
    rev |= ((nums >> i) & 1) << (16-i)

pairs = []
for M in local:
    R = np.sum((M != 0).astype(np.uint32) << np.arange(9, dtype=np.uint32),
               axis=-1, dtype=np.uint32)
    P = np.zeros((81, 81, 3, 3), dtype=np.uint32)
    for h in range(3):
        P |= cv[R[:, None, :, h, None], R[None, :, None, h, :]]
    pairs.append(P.reshape(-1, 3, 3))

# A bit-1 closed period of length 8 repeats t times, giving 8t+1
# with the singleton. Bit 0 can use one length-9 period and t-1
# length-8 periods if their boundary state is the same.
n_total = n_one = n_zero_only = 0
unresolved = []
for w, left in enumerate(groups):
    right = groups[16-w]
    B0, B1 = [rev[P[right].transpose(0, 2, 1)] for P in pairs]
    E1, E0, F0 = B1 >> 8, B0 >> 8, B0 >> 7
    for start in range(0, len(left), 48):
        ix = left[start:start+48]
        A1 = pairs[1][ix, None]
        good1 = ((A1 & E1) != 0).any(axis=(-1, -2))
        A0 = pairs[0][ix, None]
        loop8 = ((A0 & E0) != 0).any(axis=-1)
        loop9 = ((A0 & F0) != 0).any(axis=-1)
        good0 = (loop8 & loop9).any(axis=-1)
        n_total += good1.size
        n_one += int(good1.sum())
        n_zero_only += int((good0 & ~good1).sum())
        a, b = np.nonzero(~(good0 | good1))
        if a.size:
            unresolved.append(ix[a]*6561 + right[b])

def digits(v):
    return tuple((v // (81**j)) % 81 for j in (3, 2, 1, 0))

def indexed(ids, t):
    # Kronecker substitution with no carry: at most 2^(16t) local subsets.
    width = 16*t + 1
    counts = []
    for bit in (0, 1):
        block = np.eye(3, dtype=object)
        for i in ids:
            M = local[bit][i]
            packed = np.array([[sum(int(v) << (width*j) for j, v in enumerate(pol))
                                for pol in line] for line in M], dtype=object)
            block = block @ packed
        tr = int(np.linalg.matrix_power(block, t).trace())
        deg = 8*t + 1 - bit
        counts.append((tr >> (width*deg)) & ((1 << width)-1))
    return counts

print("ordered motifs; bit-1 repeat certificate; extra bit-0 certificate; unresolved:",
      n_total, n_one, n_zero_only, n_total-n_one-n_zero_only)
assert n_total == sum((-1)**j * comb(16,j) * comb(31-3*j,15) for j in range(6))
examples = [(rows.index((1,1,1,1)),)*4]
if unresolved:
    x = np.concatenate(unresolved)
    y = x.copy()
    canon = x.copy()
    for _ in range(3):
        y = (y % 81**3)*81 + y//81**3
        canon = np.minimum(canon, y)
    reps = np.unique(canon)
    print("unresolved up to cyclic row rotation:", len(reps))
    examples.extend(digits(int(k)) for k in reps[:8])
for ids in examples:
    print("rows", tuple(rows[i] for i in ids), "rank 16 counts [bit 0, bit 1]", indexed(ids, 4))
```
