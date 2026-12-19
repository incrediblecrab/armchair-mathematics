```python
from itertools import product, permutations
import numpy as np

q = 9
V = list(product(range(2), repeat=3))
L = 4*q - 4

# Both blocks contain a 3q-zero by Theorem 2.5(ii), so an unmarked
# survivor must miss 4q in BOTH blocks. The chunk/opposite-pair bound
# from turn 1 then forces three q-chunks and a zero-free residual.
def residual_orbits():
    d, f, g, h = np.indices((q,)*4, dtype=np.int16).reshape(4, -1)
    bad = np.zeros((q,)*8, dtype=bool)
    for t in range(q, L+1, q):
        for X, Y, Z in product(range(0, t+1, q), repeat=3):
            e, c, b = X-f-g-h, Y-d-g-h, Z-d-f-h
            a = t-b-c-d-e-f-g-h
            z = np.stack((a,b,c,d,e,f,g,h))
            ok = ((0 <= z) & (z < q)).all(axis=0)
            bad[tuple(z[:, ok])] = True
    for axis in range(8):
        np.logical_or.accumulate(bad, axis=axis, out=bad)
    s = sum(np.indices((q,)*7, dtype=np.int8, sparse=True))
    remaining = set()
    for a in range(q):
        for v in np.argwhere((s == L-a) & ~bad[a]):
            remaining.add((a,) + tuple(map(int, v)))
    print("labeled residuals:", len(remaining))
    # Flipping a coordinate changes its selected total X to t-X.
    # This preserves the unmarked test and permutes targets at fixed t.
    sym = []
    for p in permutations(range(3)):
        for flip in V:
            sym.append(tuple(V.index(tuple(v[p[i]] ^ flip[i] for i in range(3)))
                             for v in V))
    reps = []
    while remaining:
        r = remaining.pop()
        orbit = {tuple(r[i] for i in perm) for perm in sym}
        remaining.difference_update(orbit)
        reps.append((r, len(orbit)))
    return reps

def residual_layers(r):
    # Bit (t,X,Y,Z), in base L+1, records an exact solution of the
    # bounded multiplicity equations. No digit can carry: all <= L.
    side = L+1
    bits = 1
    for (x,y,z), cap in zip(V, r):
        stride = ((side+x)*side+y)*side+z
        power = 1
        while cap:
            take = min(power, cap)
            bits |= bits << (take*stride)
            cap -= take
            power *= 2
    nbits = side**4
    raw = np.frombuffer(bits.to_bytes((nbits+7)//8, "little"), dtype=np.uint8)
    grid = np.unpackbits(raw, bitorder="little", count=nbits).reshape((side,)*4)
    # OR over the three coordinate lifts; lifts above t are already zero.
    for axis in (3,2,1):
        a = grid.swapaxes(0, axis)
        out = a[:q].copy()
        for start in range(q, side, q):
            lift = a[start:start+q]
            out[:len(lift)] |= lift
        grid = out.swapaxes(0, axis)
    return grid

reps = residual_orbits()
print("cube symmetry orbits:", len(reps), "total orbit size:", sum(n for _, n in reps))

# The same j=3 works for both blocks if both of these layers are full:
# t_A=3q+h-1, t_B=4q-h. Their ranges coincide.
ts = list(range(3*q+1, 4*q-1))
lo = [q**3]*len(ts)
hi = [0]*len(ts)
exceptions = [0]*len(ts)
for r, weight in reps:
    grid = residual_layers(r)
    for i, t in enumerate(ts):
        # Use a residual selection and k of the three whole q-chunks.
        # This gives a certified subset of Sigma_t for EVERY placement
        # of those chunks, not just for a particular capacity vector.
        targets = np.bitwise_or.reduce([grid[t-k*q] for k in range(4)
                                        if 0 <= t-k*q <= L])
        n = int(targets.sum())
        lo[i], hi[i] = min(lo[i], n), max(hi[i], n)
        if n < q**3:
            exceptions[i] += weight
print("t, min targets, max targets, labeled residuals with a hole:")
for row in zip(ts, lo, hi, exceptions):
    print(*row)
if not any(exceptions):
    print("j=3 covers every one of", (q-2)*q**6,
          "markers for every unmarked-surviving pair at q=9")
```
