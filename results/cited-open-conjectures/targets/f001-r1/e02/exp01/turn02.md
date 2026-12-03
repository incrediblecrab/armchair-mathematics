```python
import itertools
from collections import Counter
import numpy as np

rho = np.arange(6, -1, -1, dtype=np.int16)
pairs = list(itertools.combinations(range(7), 2))
octal = 8 ** np.arange(7, dtype=np.int64)
pack = 32 ** np.arange(6, -1, -1, dtype=np.int64)

codes = np.array([32 * (rho @ octal)], dtype=np.int64)
for i, j in pairs:
    codes = np.concatenate((codes, codes + 32 * (octal[j] - octal[i]) + 1))
keys, counts = np.unique(codes, return_counts=True)
scores, idx = np.unique(keys >> 5, return_inverse=True)
B = ((scores[:, None] // octal) % 8).astype(np.int16)
T = np.zeros((len(B), 22), dtype=np.int32)
T[idx, keys % 32] = counts
assert int(T.sum()) == 2**21
del codes

perms = np.array(list(itertools.permutations(rho)), dtype=np.int16)
assert np.array_equal(perms[0], rho)
shifts = rho - perms[1:]
invs = sum((perms[1:, i] < perms[1:, j]).astype(np.int16) for i, j in pairs)
signs = (1 - 2 * (invs % 2)).astype(np.int64)

def dominant_weights(lam):
    total = sum(lam)
    prefix = list(itertools.accumulate(lam))
    def generate(a, left, cap):
        i = len(a)
        if i == 7:
            if left == 0:
                yield a
            return
        r = 7 - i
        lo = (left + r - 1) // r
        hi = min(cap, left, prefix[i] - (total - left))
        for x in range(lo, hi + 1):
            yield from generate(a + (x,), left - x, x)
    return list(generate((), total, lam[0]))

clean = []
hard = []
totals = Counter()
for g in itertools.product((2, 3), repeat=6):
    word = ''.join(map(str, g))
    lam = tuple(sum(g[i:]) for i in range(7))
    E = B + np.array(lam, dtype=np.int16)
    sign = np.ones(len(E), dtype=np.int8)
    for i, j in pairs:
        sign[E[:, i] == E[:, j]] = 0
        sign[E[:, i] < E[:, j]] *= -1
    keep = sign != 0
    shapes = np.sort(E[keep], axis=1)[:, ::-1] - rho
    assert np.all(shapes >= 0)
    sk, si = np.unique(shapes @ pack, return_inverse=True)
    S = np.zeros((len(sk), 22), dtype=np.int32)
    np.add.at(S, si, sign[keep, None] * T[keep])
    degrees = np.flatnonzero((S < 0).any(axis=0))
    if not len(degrees):
        clean.append(word)
        continue
    hard.append(word)

    parts = dominant_weights(lam)
    A = np.array(parts, dtype=np.int16)
    ak = A @ pack
    assert np.all(ak[1:] > ak[:-1])
    sentinel_keys = np.append(ak, np.iinfo(np.int64).max)
    location = np.searchsorted(ak, sk)
    assert np.array_equal(sentinel_keys[location], sk)
    initial = np.zeros((len(A), len(degrees)), dtype=np.int64)
    initial[location] = S[:, degrees]
    C = initial.copy()

    # Each subtraction uses at most 5039 previously computed entries.
    # Switch to Python integers before an int64 intermediate could overflow.
    safe = (2**63 - 1 - 2**21) // len(shifts)
    for i in range(len(A) - 1, -1, -1):
        raw = A[i] + shifts
        valid = ((raw >= 0) & (raw <= lam[0])).all(axis=1)
        target = np.sort(raw[valid], axis=1)[:, ::-1] @ pack
        j = np.searchsorted(ak, target)
        present = sentinel_keys[j] == target
        j = j[present]
        if len(j):
            assert np.all(j > i)
            C[i] -= signs[valid][present] @ C[j]
        if C.dtype != object and int(np.max(np.abs(C[i]))) > safe:
            C = C.astype(object)

    neg = np.argwhere(C < 0)
    for i, d in neg[:5]:
        print("CANDIDATE", lam, parts[i], int(degrees[d]), int(C[i, d]))
    schur_losses = np.argwhere(initial < 0)
    rescued = min((int(C[i, d]), parts[i], int(degrees[d]), int(initial[i, d]))
                  for i, d in schur_losses)
    print(word, "lambda", lam, "dominant weights", len(A),
          "negative Schur entries", len(schur_losses))
    print("  (degree, zero, positive, negative):",
          [(int(k), int((C[:, d] == 0).sum()), int((C[:, d] > 0).sum()),
            int((C[:, d] < 0).sum())) for d, k in enumerate(degrees)])
    print("  least monomial coefficient at a negative Schur entry "
          "(C, alpha, k, S):", rescued)
    totals.update(entries=C.size, zero=int((C == 0).sum()),
                  positive=int((C > 0).sum()), negative=len(neg),
                  negative_schur=len(schur_losses))
print("Words exhausted by Schur nonnegativity alone:", len(clean))
print("Words exhausted by additional monomial inversion:", hard)
print("Inversion totals:", dict(totals))
```
