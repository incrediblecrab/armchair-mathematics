```python
from itertools import permutations, product
import numpy as np

X = np.arange(16, dtype=np.uint8)

# Labels 0,...,6,7 represent F_7 and infinity; add 8 for the second copy.
def diagonal(images):
    return np.array(images + [8 + y for y in images], dtype=np.uint8)

def involution(c):
    # z -> c - 1/(z-c), interchanging c and infinity.
    return diagonal([7 if z == c else (c - pow(z-c, -1, 7)) % 7
                     for z in range(7)] + [c])

H = [involution(c) for c in (0, 1, 2)]
assert all(np.array_equal(h[h], X) and not np.any(h == X) for h in H)
T = H[0][H[1][H[2]]]
assert np.array_equal(T, diagonal([(z+4) % 7 for z in range(7)] + [7]))
print("h0*h1*h2 is translation by 4; fixed letters:", X[T == X].tolist())

def centralizer_batches(g):
    fixed = np.flatnonzero(g == X)
    seen = set(fixed)
    cycles = []
    for z in range(16):
        if z not in seen:
            orbit = []
            while z not in seen:
                seen.add(z)
                orbit.append(z)
                z = int(g[z])
            cycles.append(orbit)
    C = np.array(cycles, dtype=np.uint8)
    b, k = C.shape
    orders = np.array(list(permutations(range(b))))
    rotations = np.array(list(product(range(k), repeat=b)))
    positions = (rotations[:, :, None] + np.arange(k)) % k
    step = max(1, 8192 // len(rotations))
    for start in range(0, len(orders), step):
        orders_batch = orders[start:start+step, None, :, None]
        images = C[orders_batch, positions[None, :, :, :]].reshape(-1, b*k)
        p = np.empty((len(images), 16), dtype=np.uint8)
        p[:, C.ravel()] = images
        for perm in permutations(fixed):
            p[:, fixed] = perm
            yield p

reps = [
    ("2^8", H[0], 10321920),
    ("1^4 2^6", diagonal([(-z) % 7 for z in range(7)] + [7]), 1105920),
    ("1^4 3^4", diagonal([(2*z) % 7 for z in range(7)] + [7]), 46656),
    ("1^2 7^2", T, 196),
]
print("type: raw, no short cycles, then survivors after h0, h1, h2")
for label, g, expected in reps:
    counts = [0]*5
    for p in centralizer_batches(g):
        counts[0] += len(p)
        q = p[~np.any(np.take_along_axis(p, p, axis=1) == X, axis=1)]
        counts[1] += len(q)
        for j, h in enumerate(H, 2):
            if not len(q):
                break
            conj = h[q[:, h]]
            agreements = np.count_nonzero(q == conj, axis=1)
            # Agreements occur in h-pairs. The conjugate must be q or q^{-1}.
            assert not np.any(agreements % 2)
            inverse = np.all(np.take_along_axis(q, conj, axis=1) == X, axis=1)
            q = q[(agreements == 16) | inverse]
            counts[j] += len(q)
    print(label, counts, flush=True)
    assert counts[0] == expected and counts[-1] == 0

# Independently, all three h's would preserve {p,p^{-1}}, hence so would T.
# Order-seven T cannot interchange the two. Commuting with T would force
# p to permute its two fixed letters, giving p a cycle of length at most two.
print("Compatible nonempty orbit unions: 0. Certified weight bound: 0 < 210.")
```
