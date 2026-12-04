```python
from itertools import batched, permutations
from hashlib import sha256
import numpy as np

n = 11
X = range(n)
x = np.arange(n, dtype=np.int8)

def inverse(p):
    q = [0] * n
    for i, j in enumerate(p):
        q[j] = i
    return tuple(q)

def shift(p, t):
    return tuple((p[(i - t) % n] + t) % n for i in X)

def mask(p):
    return sum(1 << (n*i + j) for i, j in enumerate(p))

# The unique +1 edge can be translated to 0 -> 1 in exactly one way.
stages = [0] * 5
reps = set()
for batch in batched(permutations((0, *range(2, n))), 8192):
    p = np.empty((len(batch), n), dtype=np.int8)
    p[:, 0] = 1
    p[:, 1:] = batch
    stages[0] += len(p)

    p = p[(np.take_along_axis(p, p, axis=1) != x).all(axis=1)]
    stages[1] += len(p)
    d = (p - x) % n
    ok = ((d == 1).sum(axis=1) == 1) & ((d == n-1).sum(axis=1) == 1)
    p, d = p[ok], d[ok]
    stages[2] += len(p)

    # Translation rolls the displacement vector. Autocorrelation is even.
    for t in range(1, 6):
        ok = (d == np.roll(d, t, axis=1)).sum(axis=1) == 1
        p, d = p[ok], d[ok]
    stages[3] += len(p)

    dinv = (np.argsort(p, axis=1).astype(np.int8) - x) % n
    ok = np.ones(len(p), dtype=bool)
    for t in range(1, n):
        ok &= (d == np.roll(dinv, t, axis=1)).sum(axis=1) == 1
    stages[4] += int(ok.sum())
    for row in p[ok]:
        r = tuple(map(int, row))
        q = inverse(r)
        a, = (i for i in X if q[i] == (i+1) % n)
        reps.add(min(r, shift(q, -a)))

R = sorted(reps)
assert stages[0] == 3628800 and stages[4] == 2*len(R)
print("Anchored counts [all, no short cycles, unique +/-1, self-shifts, inverse-shifts]:", stages)
print("Translation/inversion orbits:", len(R))
print("SHA256 of concatenated lexicographic representatives, one byte per image:",
      sha256(b''.join(map(bytes, R))).hexdigest())

fixed = tuple((i+1) % n for i in X)
orbits = []
for r in R:
    q = inverse(r)
    orb = [mask(shift(h, t)) for t in X for h in (r, q)]
    m = mask(r)
    assert len(set(orb)) == 22 and (m & orb[1]) == 0
    assert all((m & b).bit_count() == 1 for b in orb[2:])
    assert all((m & mask(h)).bit_count() == 1 for h in (fixed, inverse(fixed)))
    orbits.append(orb)

# Common directed edges are exactly permutation agreements.
adj = [0] * len(R)
for j, orb in enumerate(orbits):
    for i in range(j):
        m = orbits[i][0]
        if all((m & b).bit_count() == 1 for b in orb):
            adj[i] |= 1 << j

counts = [1, 0, 0, 0, 0]
hit = None
def visit(prefix, avail):
    global hit
    while avail:
        bit = avail & -avail
        avail ^= bit
        i = bit.bit_length() - 1
        ext = prefix + (i,)
        counts[len(ext)] += 1
        if len(ext) < 4:
            visit(ext, avail & adj[i])
        elif hit is None:
            hit = ext

visit((), (1 << len(R)) - 1)
print("Clique counts at sizes 0 through 4:", counts)

if hit is not None:
    seeds = [R[i] for i in hit]
    factors = [fixed] + [shift(r, t) for r in seeds for t in X]
    F = [h for r in factors for h in (r, inverse(r))]
    assert len(set(F)) == len(F) == 90
    print("Fixed factor x -> x+1; four seeds in image order 0,...,10:", seeds)

    # Proposition 2.13: rows 0,1 are the base antipodes, then ordered pairs.
    pairs = [(i, j) for i in X for j in X if i != j]
    idx = {pair: k for k, pair in enumerate(pairs, 2)}
    A = np.zeros((112, 112), dtype=np.int64)
    A[0, :n] = A[1, n:2*n] = 1
    for (i, j), k in idx.items():
        A[k, i] = A[k, n+j] = 1
    for c, h in enumerate(F, 2*n):
        for i in X:
            A[idx[i, h[i]], c] = 1

    I = np.eye(112, dtype=np.int64)
    ar = [1, 0] + [idx[j, i] for i, j in pairs]
    ac = list(range(n, 2*n)) + list(X) + [c ^ 1 for c in range(2*n, 112)]
    assert np.all(A.sum(axis=0) == 11) and np.all(A.sum(axis=1) == 11)
    for G, a in ((A @ A.T, ar), (A.T @ A, ac)):
        assert all(a[i] != i and a[a[i]] == i for i in range(112))
        assert np.array_equal(G, 10*I + 1 - I[a])

    rows = (0, idx[0, 1], idx[2, 0])
    cols = []
    for i in range(3):
        c, = np.flatnonzero(A[rows[i]] & A[rows[(i+1) % 3]])
        cols.append(int(c))
    assert len(set(cols)) == 3
    print("Certified: binary 112x112, all sums 11, both Gram identities exact.")
    print("Girth 6 witness, alternating row/column indices:", list(zip(rows, cols)))
```
