```python
import numpy as np
from collections import Counter
from types import SimpleNamespace

A = 2*np.eye(7, dtype=np.int16)
for i, j in [(1,3), (3,4), (2,4), (4,5), (5,6), (6,7)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
rows = A.tolist()
unit = [tuple(int(i == j) for j in range(7)) for i in range(7)]

def orbit(start, step):
    points, index = [start], {start: 0}
    parent, gen, rank, trans = [-1], [-1], [0], []
    for k, p in enumerate(points):
        row = []
        for s in range(7):
            q = step(p, s)
            if q not in index:
                index[q] = len(points)
                points.append(q)
                parent.append(k)
                gen.append(s)
                rank.append(rank[k]+1)
            row.append(index[q])
        trans.append(row)
    return SimpleNamespace(points=points, index=index, parent=parent, gen=gen,
                           rank=np.array(rank), S=np.array(trans, dtype=np.int32))

def root_step(p, s):
    q = list(p)
    q[s] -= sum(a*b for a,b in zip(p, rows[s]))
    return tuple(q)

def weight_step(p, s):
    return tuple(a-p[s]*b for a,b in zip(p, rows[s]))

roots = orbit(unit[0], root_step).points
assert len(roots) == 126
R = np.array(sorted((r for r in roots if min(r) >= 0),
                    key=lambda r: (sum(r), r)), dtype=np.int16)
assert R.shape == (63,7)
RA = R @ A
height = R.sum(axis=1, dtype=np.int16)
bits = np.array([1 << k for k in range(63)], dtype=np.uint64)
lut = np.array([i.bit_count() for i in range(256)], dtype=np.uint8)

def pop(a):
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(a)
    b = np.ascontiguousarray(a).view(np.uint8).reshape(a.shape+(8,))
    return lut[b].sum(axis=-1, dtype=np.uint8)

def subword_order(o):
    # H[w,x]: the coset of x is obtained by a subword of the minimal lift of w.
    n = len(o.points)
    H = np.zeros((n,n), dtype=bool)
    H[0,0] = True
    for w in range(1,n):
        prev = H[o.parent[w]]
        H[w] = prev | prev[o.S[:,o.gen[w]]]
    return H

def flag(i, expected, fixed):
    o = orbit(unit[i], weight_step)
    n = len(o.points)
    assert n == expected
    o.V = np.array(o.points, dtype=np.int16)
    o.H = subword_order(o)
    o.F = np.empty((n,63), dtype=np.int32)
    o.mask = np.zeros((n,n), dtype=np.uint64)
    for k in range(63):
        reflected = o.V - (o.V @ R[k])[:,None]*RA[k]
        o.F[:,k] = [o.index[tuple(v)] for v in reflected.tolist()]
        o.mask |= o.H[:,o.F[:,k]].astype(np.uint64)*bits[k]
    assert np.all((o.F == np.arange(n)[:,None]).sum(axis=1) == fixed)
    o.length = o.rank + fixed
    o.degree = pop(o.mask)
    assert np.array_equal(o.degree.diagonal(), o.length)
    return o

a, b = flag(0,126,30), flag(1,576,21)
o = orbit((0,0), lambda p,s: (int(a.S[p[0],s]), int(b.S[p[1],s])))
n = len(o.points)
assert n == 4032
i, j = np.array(o.points).T
pair_id = np.full((126,576), -1, dtype=np.int32)
pair_id[i,j] = np.arange(n)
F = pair_id[a.F[i], b.F[j]]
assert F.min() >= 0
assert np.all(F[F,np.arange(63)] == np.arange(n)[:,None])
assert np.all((F == np.arange(n)[:,None]).sum(axis=1) == 15)
L = o.rank + 15
H = subword_order(o)

# The sign of <x(omega1+omega2), beta> orients every nonfixed move.
# All fixed labels go down from the maximal lift.
up = (a.V[i]+b.V[j]) @ R.T > 0
assert np.array_equal(up, L[F] > L[:,None])
assert np.array_equal((~up).sum(axis=1), L)
upmask = (up*bits).sum(axis=1, dtype=np.uint64)

# For the minimal lift u, store u(alpha_j), j=3,...,7. The maximal
# lift u*w_J sends those simple roots to the negatives in reverse order.
images = np.empty((n,5,7), dtype=np.int16)
images[0] = np.eye(7, dtype=np.int16)[2:]
for x in range(1,n):
    p, s = o.parent[x], o.gen[x]
    images[x] = images[p]
    images[x,:,s] -= images[p] @ A[:,s]
reflected_height = images.sum(axis=2, dtype=np.int16)[:,:,None] - (images @ RA.T)*height
maximal = (reflected_height > 0).all(axis=1)
assert np.array_equal(maximal, maximal[F,np.arange(63)])
cover = L[F] == L[:,None]+1
assert np.all(maximal[cover])

D = np.empty((n,n), dtype=np.uint8)
for w in range(n):
    inside = a.H[i[w],i] & b.H[j[w],j]
    assert np.array_equal(inside, H[w])
    mask = a.mask[i[w],i] & b.mask[j[w],j]
    D[w] = pop(mask)
    assert np.array_equal(D[w,inside], (L + pop(mask & upmask))[inside])
    assert D[w,w] == L[w] and np.all(D[w,inside] >= L[w])

positive = H & (D > L[:,None])
zero = H & (D == L[:,None])

def columns_as_ints(M):
    return [int.from_bytes(row.tobytes(), "little")
            for row in np.packbits(M.T, axis=1, bitorder="little")]

# Each bit is a top. Propagate positivity down covers simultaneously
# for all tops, checking that the covers generate the exact subword order.
above = columns_as_ints(positive)
zero_bits = columns_as_ints(zero)
order_bits = columns_as_ints(H)
closure = [1 << x for x in range(n)]
for x in reversed(range(n)):
    for y in F[x,cover[x]]:
        above[x] |= above[y]
        closure[x] |= closure[y]
    assert closure[x] == order_bits[x]

stats, detector_hist, cover_hist, eligible_tops = Counter(), Counter(), Counter(), set()
best = None
for x in range(n):
    pending = zero_bits[x] & above[x]
    y = F[x]
    while pending:
        bit = pending & -pending
        pending ^= bit
        w = bit.bit_length()-1
        eligible_tops.add(w)
        valid = up[x] & H[w,y]
        good = valid & positive[w,y]
        keep = valid & maximal[x]
        det = good & keep
        flat = keep & zero[w,y]
        assert np.array_equal(keep, det | flat)
        d1 = a.degree[i[w],i[y]] > a.length[i[w]]
        d2 = b.degree[j[w],j[y]] > b.length[j[w]]
        nd, nc = int(det.sum()), int((det & cover[x]).sum())
        lost = int((good & ~maximal[x]).sum())
        ns = int((det & (height == 1)).sum())
        detector_hist[nd] += 1
        cover_hist[nc] += 1
        stats.update({
            "eligible": 1, "failures": int(nd == 0),
            "without_positive_simple_detector": int(ns == 0),
            "up_nonmax_positive": lost,
            "up_nonmax_zero": int((valid & ~maximal[x] & ~good).sum()),
            "up_max_positive": nd, "up_max_zero": int(flat.sum()),
            "up_max_zero_positive_with_only_flag1": int((flat & d1).sum()),
            "up_max_zero_positive_with_only_flag2": int((flat & d2).sum()),
            "up_max_zero_positive_with_either_single_flag": int((flat & (d1|d2)).sum()),
        })
        score = (-nd, int(ns == 0), int((flat & d1).any()), lost, -int(L[w]))
        if best is None or score > best[0]:
            best = (score, x, w)

print("tops, comparable pairs, zero pairs, eligible tops:",
      n, int(H.sum()), int(zero.sum()), len(eligible_tops))
print("counts:", dict(stats))
print("eligible pairs by number of maximal detectors:", sorted(detector_hist.items()))
print("eligible pairs by number of detecting covers:", sorted(cover_hist.items()))

wJ = "".join(str(s) for k in range(3,8) for s in range(k,2,-1))
def word(v):
    seq = []
    while v:
        seq.append(str(o.gen[v]+1))
        v = o.parent[v]
    return "".join(seq)+wJ

if best is not None:
    _, x, w = best
    z = int(np.flatnonzero(positive[w] & H[:,x])[0])
    def direct(v):
        return int(H[w,F[v]].sum())
    print("Selected pair: FAILURE if maximal detector count is zero, else near miss.")
    for name,v in [("x",x), ("w",w), ("z",z)]:
        assert direct(v) == D[w,v]
        print(name, "reduced word", word(v), "length", int(L[v]), "degree", direct(v))
    print("All upward maximal neighbors: root in Bourbaki simple coordinates,"
          " endpoint length, joint degree, flag1-only defect, flag2-only defect")
    for k in np.flatnonzero(up[x] & maximal[x] & H[w,F[x]]):
        v = F[x,k]
        assert direct(v) == D[w,v]
        print(R[k].tolist(), int(L[v]), direct(v),
              int(a.degree[i[w],i[v]])-int(a.length[i[w]]),
              int(b.degree[j[w],j[v]])-int(b.length[j[w]]))
```
