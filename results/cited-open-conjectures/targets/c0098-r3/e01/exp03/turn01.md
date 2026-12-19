```python
from collections import Counter
from itertools import combinations, product
import numpy as np
from sympy import Matrix

def projective_forms(p):
    return np.array([
        (0,) * k + (1,) + tail
        for k in range(4)
        for tail in product(range(p), repeat=3-k)
    ], dtype=np.int32)

def normalize(v, p):
    s = pow(next(x for x in v if x % p), -1, p)
    return tuple(x * s % p for x in v)

def search(p):
    E = np.eye(4, dtype=np.int32)
    roots = [E[i] + s * E[j] for i, j in combinations(range(4), 2)
             for s in (1, -1)]
    if p == 23:
        roots += list(E) + [(1,) + t for t in product((1, -1), repeat=3)]
    R = np.asarray(roots, dtype=np.int32) % p
    assert len({normalize(tuple(map(int, v)), p) for v in R}) == len(R) == p + 1

    H = projective_forms(p)
    assert len(H) == p**3 + p**2 + p + 1
    values = (H @ R.T) % p

    # Map every nonzero four-vector to the ID of its one-dimensional subspace.
    weights = np.array([p**3, p**2, p, 1], dtype=np.int32)
    lookup = np.full(p**4, -1, dtype=np.int32)
    for s in range(1, p):
        lookup[((s * H) % p) @ weights] = np.arange(len(H), dtype=np.int32)
    assert lookup[0] == -1 and np.all(lookup[1:] >= 0)

    hist, per_deletion = Counter(), []
    best, witness = p**2 + p + 2, None
    for omit in range(len(R)):
        keep = np.delete(np.arange(len(R)), omit)
        P = R[keep]
        # An invertible four-row minor certifies nonplanarity in every valid chart.
        frame, det = next((f, d) for f in combinations(range(p), 4)
                          if (d := int(Matrix(P[list(f)].tolist()).det()) % p))
        V = values[:, keep]
        valid = np.flatnonzero(np.all(V != 0, axis=1))
        i, j = np.triu_indices(p, 1)
        local = Counter()
        for start in range(0, len(valid), 128):
            h = valid[start:start+128]
            t = V[h]
            d = (t[:, i, None] * P[j] - t[:, j, None] * P[i]) % p
            ids = np.sort(lookup[d @ weights], axis=1)
            assert np.all(ids[:, 0] >= 0)
            counts = 1 + np.count_nonzero(ids[:, 1:] != ids[:, :-1], axis=1)
            local.update(map(int, counts))
            row = int(np.argmin(counts))
            if int(counts[row]) < best:
                best = int(counts[row])
                witness = (omit, tuple(map(int, H[h[row]])),
                           tuple(map(int, keep[list(frame)])), det)
        assert sum(local.values()) == len(valid)
        hist.update(local)
        per_deletion.append((len(valid), min(local), max(local)))

    # Recount the minimizer independently from ordinary affine differences.
    omit, lam, frame, det = witness
    affine = []
    for k, v in enumerate(R.tolist()):
        if k != omit:
            s = pow(sum(a*b for a, b in zip(lam, v)) % p, -1, p)
            affine.append(tuple(s*x % p for x in v))
    dirs = Counter(normalize(tuple(y-x for x, y in zip(a, b)), p)
                   for a, b in combinations(affine, 2))
    assert len(set(affine)) == p and len(dirs) == best
    assert sum(dirs.values()) == p*(p-1)//2

    print("p =", p, "projective planes =", len(H),
          "valid (deletion, chart) pairs =", sum(hist.values()))
    print("(valid charts, min, max) -> number of deletions:",
          sorted(Counter(per_deletion).items()))
    print("directions -> number of pairs:", sorted(hist.items()))
    print("minimizer: omit =", R[omit].tolist(), "lambda =", lam,
          "directions =", best, "secants per direction -> frequency =",
          sorted(Counter(dirs.values()).items()))
    print("independent retained rows =", R[list(frame)].tolist(),
          "determinant mod p =", det)
    if best <= p:
        print("COUNTEREXAMPLE: affine points =", affine,
              "normalized directions =", sorted(dirs))

for prime in (11, 23):
    search(prime)
```
