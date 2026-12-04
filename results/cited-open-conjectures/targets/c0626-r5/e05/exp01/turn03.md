```python
import numpy as np
from collections import Counter

# In the only exceptional orbit, GL(3,2) on points 1..7 is transitive
# on the location of the 7->6 drop. Fix the drop at point 1.
P = [1,2,3,4,5,6,7,8,0]
free = [2,4,5,6]
cap = [6,7,7,7,7,7,7,7,5]
a0 = 546946
def digits(v):
    return [(v >> (5*j)) & 31 for j in range(4)]
def encode(v):
    return sum(int(x) << (5*j) for j,x in enumerate(v))
def unpack(p):
    return np.array([(p >> j) & 1 for j in range(5)], dtype=np.int16)
A = digits(a0)

# Changing column 5 of the ambient automorphism fixes the normalized
# basis. Since some free point has fifth coordinate 2 mod 4, these
# changes give 16 distinct middle-bit assignments, all equivalent.
middle_orbit = {encode([v ^ (u if v & 16 else 0) for v in A]) for u in range(16)}
assert len(middle_orbit) == 16
print("equivalent middle lifts:", sorted(middle_orbit))

p = np.array([unpack(v) for v in P])
a = p.copy()
for i,v in zip(free,A):
    a[i] += 2*unpack(v)
mask = np.arange(512)
M = ((mask[:,None] >> np.arange(9)) & 1).astype(np.int16)
W = M.sum(axis=1)
S = M @ a
par = ((M @ p) % 2) @ (1 << np.arange(5))
cover = [set() for _ in range(16)]
for x in mask[(W % 2 == 0) & (par == 0)]:
    k = sum(int(M[x,i]) << j for j,i in enumerate(free))
    raw = S[x] + 2*S
    for y in mask[np.all(raw % 4 == 0, axis=1)]:
        base = W[x]+2*W[y]
        ban = (int(y) & 256) | (int(x) & int(y) & 1)
        z = mask[((mask & ban) == 0) & ((base+4*W == 8) | (base+4*W == 40))]
        carry = int(((raw[y]//4 % 2) @ (1 << np.arange(5))))
        cover[k].update(map(int, par[z] ^ carry))
H = np.arange(1<<20, dtype=np.uint32)
for k,vs in enumerate(cover):
    v = np.zeros(len(H),dtype=np.uint8)
    for j in range(4):
        if k >> j & 1:
            v ^= ((H >> (5*j)) & 31).astype(np.uint8)
    bad = np.zeros(32,dtype=bool)
    bad[list(vs)] = True
    H = H[~bad[v]]
assert 721026 in H
# Column changes e5 -> e5+2u preserve a0 and act on the top-bit lifts.
shifts = {encode([u if v&16 else 0 for v in A]) for u in range(32)}
hs = set(map(int,H))
reps = []
while hs:
    h = min(hs)
    orb = {h ^ s for s in shifts}
    assert orb <= hs
    reps.append(h)
    hs -= orb
print("uncovered top lifts:", len(H), "column-shear orbits:",len(reps),
      "first reps:", reps[:32],flush=True)

shape = (8,)*5
L = np.indices(shape,dtype=np.int16).reshape(5,-1)
def heavy_reach(h):
    g = a.copy()
    for i,v in zip(free,digits(h)):
        g[i] += 4*unpack(v)
    R = np.zeros(shape,dtype=np.uint64)
    R[(0,)*5] = 1
    for row,lim in zip(g,cap):
        old = R.copy()
        for c in range(1,lim+1):
            R |= np.roll(old,tuple(map(int,c*row)),axis=(0,1,2,3,4)) << np.uint64(c)
    assert int(R[(0,)*5]) & ((1<<8)|(1<<40)) == 0
    return R
dist = Counter()
for h in reps[:128]:
    R = heavy_reach(h)
    ok = np.ones(8**5,dtype=bool)
    counts = []
    for c in (1,2,3):
        lengths = R[tuple((-c*L) % 8)]
        ok &= (lengths & np.uint64((1<<(8-c))|(1<<(40-c)))) == 0
        counts.append(int(ok.sum()))
    dist[tuple(counts)] += 1
print("one-light extension: histogram of survivors after c=1,2,3:",sorted(dist.items()))
```
