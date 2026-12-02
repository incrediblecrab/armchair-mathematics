```python
from itertools import permutations, product
from collections import Counter
import numpy as np

I = np.eye(3, dtype=np.int64)
A = np.array([[9, 2, 6], [2, 9, -6], [-6, 6, 7]], dtype=np.int64)
signs = np.array(list(product((1, -1), repeat=3)), dtype=np.int64)
axes = signs[signs[:, 0] == 1]

# Audit the synchronized-axis premise for every CRT residue pair.
def norm(v):
    return int(v @ v)

def zero5(v):
    return bool(np.any(v % 5 == 0))

classes = Counter()
for u in map(np.array, product(range(3), repeat=3)):
    if norm(u) % 3 or not u.any():
        continue
    E = [e for e in axes if (e @ u) % 3 == 0]
    assert len(E) == 1
    e = E[0]
    for w in map(np.array, product(range(5), repeat=3)):
        if norm(w) % 5 != 2:
            continue
        if zero5(w):
            classes["already has a zero mod 5"] += 1
            continue
        B = [b for b in signs if np.all((w - 2*b) % 5 == 0)]
        assert len(B) == 1
        b = B[0]
        aligned = any(np.all((u - s*b) % 3 == 0) for s in (1, -1))
        # H_e(v) = 2(e.v)e/3 - v is integral since e.u = 0 mod 3.
        image5 = (2 * pow(3, -1, 5) * (e @ w) * e - w) % 5
        assert zero5(image5) == (not aligned)
        classes["synchronized" if aligned else "reflection gives a zero mod 5"] += 1
print("CRT premise:", dict(classes))

def stays_synchronized(M, p, b):
    # The input residues are 2b mod 5 and independently +/-b mod 3.
    y = M @ b
    u5 = (pow(p, -1, 5) * y) % 5
    u3 = (pow(p, -1, 3) * y) % 3
    return any(np.all((u5 - c) % 5 == 0)
               and any(np.all((u3 - s*c) % 3 == 0) for s in (1, -1))
               for c in signs)

print("A^T A:", (A.T @ A).tolist())
assert np.array_equal(A.T @ A, 121*I)
print("A on four sign axes:", (axes @ A.T).tolist())
conjugates = {}
for perm in permutations(range(3)):
    for s in signs:
        S = s[:, None] * I[list(perm)]
        M = S @ A @ S.T
        conjugates[tuple(M.flat)] = M
mats = list(conjugates.values())
assert all(not stays_synchronized(M, 11, b) for M in mats for b in axes)

V = np.array(list(product(range(11), repeat=3)), dtype=np.int64)
hits = np.zeros(len(V), dtype=np.int64)
kernels = set()
for M in mats:
    mask = np.all((V @ M.T) % 11 == 0, axis=1)
    assert int(mask.sum()) == 121
    kernels.add(mask.tobytes())
    hits += mask
print("distinct conjugates, distinct kernels:", len(mats), len(kernels))
Q = (V*V).sum(axis=1) % 11
squares = {i*i % 11 for i in range(1, 11)}
for r in range(11):
    h = hits[Q == r]
    print("norm", r, "total", len(h), "covered", int((h > 0).sum()),
          "multiplicity:count", dict(sorted(Counter(map(int, h)).items())))
    if r:
        assert np.all(h == (2 if (-r) % 11 in squares else 0))
    else:
        assert np.all(hits[(Q == 0) & V.any(axis=1)] == 1)
        assert hits[~V.any(axis=1)].item() == len(mats)
print("necessary n mod 11 under omission:",
      [n for n in range(11) if (-(20*n+2)) % 11 not in squares | {0}])
```
