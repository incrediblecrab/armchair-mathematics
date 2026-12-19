```python
import itertools as it
from collections import Counter
import numpy as np

# Cube vertices are three-bit integers; lengths are in lexicographic edge order.
axes = (1, 2, 4)
edges = sorted((u, u ^ h) for u in range(8) for h in axes if u < (u ^ h))
def ei(u, v):
    return edges.index(tuple(sorted((u, v))))

faces = []
for h in axes:
    p, q = (j for j in axes if j != h)
    for z in (0, h):
        t = [z, z ^ p, z ^ p ^ q, z ^ q]
        s = [u ^ h for u in t]
        faces.append([ei(t[i], t[(i+1)%4]) for i in range(4)] +
                     [ei(s[i], s[(i+1)%4]) for i in range(4)] +
                     [ei(t[i], s[i]) for i in range(4)])

ids = np.arange(3**12, dtype=np.int32).reshape((3,)*12)
keep = np.ones(ids.shape, dtype=bool)
for perm in it.permutations(axes):
    for flip in range(8):
        g = [flip ^ sum(perm[i] for i in range(3) if v & (1 << i))
             for v in range(8)]
        keep &= ids <= ids.transpose([ei(g[u], g[v]) for u, v in edges])
reps = ids[keep]
lengths = 1 + np.column_stack(np.unravel_index(reps, ids.shape))
face_lengths = np.column_stack([lengths[:, f[:4]].sum(1) for f in faces])
# Any 3- or 5-cycle would project to a core square of total length 5.
qualified = (face_lengths != 5).all(1)
bip = (face_lengths % 2 == 0).all(1)
print("edge order:", edges)
print("orbit representatives / qualifying / qualifying bipartite:",
      len(reps), int(qualified.sum()), int((qualified & bip).sum()), flush=True)
reps, lengths = reps[qualified & ~bip], lengths[qualified & ~bip]

# Average the five independent color classes over ALL maps of the base to C5.
# Compute each exact missing-triple mass by splitting at a facial square.
B = np.zeros((5, 5), dtype=np.int64)
for j in range(5):
    B[j, (j+1)%5] = B[j, (j-1)%5] = 1
P = [np.linalg.matrix_power(B, j) for j in (1, 2, 3)]
digits = list(it.product(range(3), repeat=4))
grid = np.indices((5,)*4)
outside = np.empty((81, 81, 125), dtype=np.int64)
for bi, d in enumerate(digits):
    T = np.ones((5,)*4, dtype=np.int64)
    for i in range(4):
        T *= P[d[i]][grid[i], grid[(i+1)%4]]
    def fill(t, i, code):
        if i == 4:
            outside[bi, code] = t[0].ravel()
            return
        for j in range(3):
            new = np.moveaxis(np.moveaxis(t, i, -1) @ P[j], -1, i)
            fill(new, i+1, 3*code+j)
    fill(T, 0, 0)

cmask = np.array([(1 << j) | (1 << ((j+2)%5)) for j in range(5)])
unused_minus_one = np.array([4 - j.bit_count() for j in range(32)])
def rim_table(d):
    dist = np.array(d) + 1
    n = int(dist.sum())
    # Adjacent a,c or a,d is illegal (5-cycle); distance 3 from b is redundant.
    triples = [(a, (b-1)%n, (b+1)%n, b)
               for b in range(n) for a in range(n)
               if min((a-b)%n, (b-a)%n) >= 4]
    sign = np.array(list(it.product((-1, 1), repeat=n)), dtype=np.int8)
    sign = sign[sign.sum(1) % 5 == 0]
    walk = np.zeros((len(sign), n), dtype=np.int8)
    walk[:, 1:] = sign[:, :-1].cumsum(1) % 5
    k = walk[:, dist.cumsum()[:3]].astype(np.int32) @ [25, 5, 1]
    z = np.bincount(k, minlength=125).astype(np.int64)
    masks = cmask[walk]
    delta = np.empty((125, len(triples)), dtype=np.int64)
    for j, (a, c, e, b) in enumerate(triples):
        values = unused_minus_one[masks[:, a] | masks[:, c] | masks[:, e]]
        # bincount uses doubles for weights, but these integer sums have
        # absolute value at most 4*2**12, far below the exact-integer limit.
        delta[:, j] = np.bincount(k, weights=values, minlength=125)
    return z, delta, triples

tables = [rim_table(d) for d in digits]
enc = np.array([27, 9, 3, 1])
H = np.zeros(len(reps), dtype=np.int64)
bad = np.zeros(len(reps), dtype=np.int64)
bad_faces = bad.copy()
worst = bad.copy()
screened = 0
for fi, f in enumerate(faces):
    x = lengths[:, f] - 1
    top, bot, spoke = (x[:, i:i+4] @ enc for i in (0, 4, 8))
    for j, (z, delta, triples) in enumerate(tables):
        idx = np.flatnonzero(top == j)
        if not len(idx):
            continue
        env = outside[bot[idx], spoke[idx]]
        h = env @ z
        if fi == 0:
            H[idx] = h
        else:
            assert np.array_equal(H[idx], h)
        if triples:
            deficits = env @ delta
            neg = (deficits < 0).sum(1)
            bad[idx] += neg
            bad_faces[idx] += neg > 0
            worst[idx] = np.minimum(worst[idx], deficits.min(1))
            screened += len(idx)*len(triples)

assert np.all(H > 0)
unc = np.flatnonzero(bad)
print("nonbipartite reps / universally certified / not certified:",
      len(reps), len(reps)-len(unc), len(unc))
print("tested port triples / negative deficits:", screened, int(bad.sum()))
print("number of faces with a negative deficit:", sorted(Counter(bad_faces).items()))
print("negative triples per unresolved base (histogram):", sorted(Counter(bad[unc]).items()))
from fractions import Fraction
for i in sorted(unc, key=lambda i: Fraction(int(worst[i]), int(H[i])))[:8]:
    print("unresolved:", tuple(map(int, lengths[i])), "rooted maps", H[i],
          "bad triples", bad[i], "least missing mass",
          Fraction(int(H[i]+worst[i]), int(H[i])))
```
