```python
from itertools import combinations, product
import numpy as np

# Quotient IDs: x_i=i, y_i=4+i. Lift IDs: (u,t)=u+8*t.
tree = {(0,1), (1,2), (2,3), (0,4), (4,5), (5,6), (6,7)}
omit = {(0,2), (1,3), (6,4), (6,5)}
internal = {(u,v) for u in range(8) for v in range(8)
            if u != v and u//4 == v//4} - omit
fixed = internal | {(0,4), (1,5)}
base = sorted(fixed - tree)
assert tree <= fixed and len(base) == 15
print("Zero tree:", sorted(tree), "free bits 0..14:", base, flush=True)

def crossings(L, R, u, v):
    a, b = (L >> u) & 1, (L >> (8+u)) & 1
    c, d = (R >> v) & 1, (R >> (8+v)) & 1
    return (a & c) + (b & d), (a & d) + (b & c)

# A cut is (L,S,R), with nonempty L,R. For a strong-connectivity
# failure or a sole-heavy-arc witness, no tree or base arc may cross.
subs = np.arange(65536, dtype=np.uint32)
deletions = [sum(1 << i for i in s) for k in range(3)
             for s in combinations(range(16), k)]
assert len(deletions) == 137
blocks = []
for S in deletions:
    L = subs[((subs & S) == 0) & (subs != 0) & (subs != (65535 ^ S))]
    R = L ^ (65535 ^ S)
    ok = np.ones(len(L), dtype=bool)
    for u,v in tree:
        ok &= crossings(L, R, u, v)[0] == 0
    L, R = L[ok], R[ok]
    ones = np.zeros(len(L), dtype=np.uint32)
    zeros = ones.copy()
    for j,(u,v) in enumerate(base):
        a,b = crossings(L, R, u, v)
        ones |= (a != 0).astype(np.uint32) << j
        zeros |= (b != 0).astype(np.uint32) << j
    ok = (ones & zeros) == 0
    blocks.append((L[ok], R[ok], ones[ok], zeros[ok]))
L,R,base1,base0 = (np.concatenate(col) for col in zip(*blocks))
cross = {(u,v): crossings(L,R,u,v) for u in range(4,8) for v in range(4)}
print("Cuts compatible with the 22 nonheavy arc orbits:", len(L), flush=True)

N = 1 << 21
words = np.arange(N, dtype=np.uint32)
pc = np.array([i.bit_count() for i in range(65536)], dtype=np.uint8)
weight = pc[words & 65535] + pc[words >> 16]
low = np.flatnonzero(weight <= 4)
assert len(low) == 7547
cat = np.array([7 if f & 1 else (f >> 1).bit_count()
                for f in range(128)], dtype=np.uint8)
score = np.array([-1 if f & 1 else (f >> 1).bit_count()
                  for f in range(128)], dtype=np.int8)

def mark(table, one, zero, flag):
    # Mark every voltage word extending one of these partial assignments.
    packed = one.astype(np.uint64) | (zero.astype(np.uint64) << 21)
    for p in np.unique(packed).tolist():
        a, b = p & (N-1), p >> 21
        key = tuple(1 if (a >> j) & 1 else 0 if (b >> j) & 1 else slice(None)
                    for j in range(20,-1,-1))
        table[key] |= np.uint8(flag)

hist = np.zeros((22,8), dtype=np.int64)
best = {}
nmat = 0
for rows in product(*(list(combinations(range(4),d)) for d in (1,1,3,1))):
    if tuple(sum(v in row for row in rows) for v in range(4)) != (1,1,2,2):
        continue
    nmat += 1
    heavy = [(4+i,v) for i,row in enumerate(rows) for v in row]
    ones, zeros = base1.copy(), base0.copy()
    for j,e in enumerate(heavy, 15):
        a,b = cross[e]
        ones |= (a != 0).astype(np.uint32) << j
        zeros |= (b != 0).astype(np.uint32) << j
    conflict = ones & zeros
    flags = np.zeros(N, dtype=np.uint8)
    table = flags.reshape((2,)*21)
    valid = conflict == 0
    mark(table, ones[valid], zeros[valid], 1)  # empty cut
    for i,e in enumerate(heavy):
        bit = 1 << (15+i)
        other = (N-1) ^ bit
        valid = (conflict & other) == 0
        for voltage,count in enumerate(cross[e]):
            take = valid & (count == 1)  # exactly one lifted arc, not its mate
            a = (ones[take] & other) | (bit if voltage else 0)
            b = (zeros[take] & other) | (0 if voltage else bit)
            mark(table, a, b, 2 << i)

    for label,idx in (("weight<=4", low), ("unrestricted", None)):
        vals = score[flags[low]] if idx is not None else score[flags]
        pos = int(vals.argmax())
        w = int(low[pos]) if idx is not None else pos
        rank = int(vals[pos])
        if label not in best or rank > best[label][0]:
            best[label] = (rank, tuple(sum(1<<v for v in r) for r in rows),
                           w, int(flags[w]), [e for j,e in enumerate(base+heavy)
                                              if (w >> j) & 1])
    hist += np.bincount(weight*8 + cat[flags], minlength=22*8).reshape(22,8)

assert nmat == 18 and hist.sum() == nmat*N
assert hist[:5].sum() == nmat*7547
print("Matrices:", nmat, "histogram columns: 0,1,2,3,4,5,6 witnessed orbits; not strong-3")
for k in range(5):
    print("weight", k, hist[k].tolist())
print("weight<=4:", hist[:5].sum(axis=0).tolist())
print("all weights:", hist.sum(axis=0).tolist())
print("Best (score, matrix row masks, voltage word, flags, voltage-one arcs):", best)
```
