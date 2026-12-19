```python
from itertools import combinations_with_replacement, permutations, product
from functools import cache
from collections import Counter
from math import comb, factorial, prod
import hashlib, json, tempfile
import numpy as np

# Phase 1: regenerate shapes and apply a universal cardinality cut.
# No quotient labeling of one fiber is assumed to agree with another.
shape, groups, pairs, arrangements = [], [[] for _ in range(30)], [], []
for z in combinations_with_replacement(range(8), 7):
    n = sum(z)
    if n > 29:
        continue
    groups[n].append(len(shape))
    shape.append(z[::-1])
    pairs.append(sum(comb(c, 2) for c in z))
    arrangements.append(factorial(7) // prod(factorial(v) for v in Counter(z).values()))

# H[i,t,s] is a lower bound, valid for EVERY labeling of shape i, on
# the number of quotient sums attainable with length t and slack >= s.
# For this cardinality only, b -> u*b+v acts by q -> u*q+t*v, a
# bijection at fixed t. Two distinct columns carrying the two largest
# capacities can therefore be sent to 0 and 1. We retain no quotient
# residues from this normalization, only the minimum cardinality.
H = np.empty((len(shape), 15, 7), dtype=np.int8)
for i, z in enumerate(shape):
    labels = np.array([z[:2] + p for p in sorted(set(permutations(z[2:])))],
                      dtype=np.int16)
    dp = np.full((len(labels), 15, 7), -1000, dtype=np.int16)
    dp[:, 0, 0] = 0
    for b in range(7):
        c = labels[:, b, None, None]
        old = dp
        dp = old.copy()
        for k in range(1, int(c.max()) + 1):
            v = np.roll(old[:, :-k], (k*b) % 7, axis=2) + k*(c-k)
            np.maximum(dp[:, k:], np.where(c >= k, v, -1000), out=dp[:, k:])
    for s in range(7):
        H[i, :, s] = (dp >= s).sum(axis=2).min(axis=0)
assert np.all(H[:, 0, 0] == 1) and np.all(H[:, 0, 1:] == 0)
H[H == 0] = -20  # Impossible operands cannot yield a positive CD bound.

low = np.array([(1 << m) - 1 for m in range(8)], dtype=np.uint8)
high = np.array([127 ^ ((1 << (7-m)) - 1) for m in range(8)], dtype=np.uint8)

@cache
def half(n, m, right):
    ids = list(product(groups[n], groups[m]))
    result = []
    for start in range(0, len(ids), 256):
        block = ids[start:start+256]
        ii, jj = np.array(block).T
        X, Y = H[ii], H[jj]
        # best[row-total parity, total length / 2, required slack].
        best = np.full((len(block), 2, 8, 7), -20, dtype=np.int8)
        for t in range(min(n, 14) + 1):
            for u in range(t % 2, min(m, 14-t) + 1, 2):
                out = best[:, t % 2, (t+u)//2]
                for s in range(7):
                    v = X[:, t, s, None] + Y[:, u, :7-s] - 1
                    np.maximum(out[:, s:], v, out=out[:, s:])
        best = np.clip(best, 0, 7)
        # Intersect low and high masks iff two cardinalities sum to >= 8.
        # Reverse the length and slack indices to join at (14,6).
        masks = high[best[:, :, ::-1, ::-1]] if right else low[best]
        for (i, j), mask in zip(block, masks):
            result.append((i, j, pairs[i]+pairs[j],
                           int.from_bytes(mask.tobytes(), "little")))
    return result

profiles = ordered = canonical = cut = 0
residual = []
hist = Counter()
for a in range(29//4 + 1):
    for b in range(a, (29-a)//3 + 1):
        for c in range(b, (29-a-b)//2 + 1):
            d = 29-a-b-c
            profiles += 1
            need = (sum(comb(n, 2) for n in (a,b,c,d)) + 7)//8
            rhs = half(c, d, True)
            for i, j, x, leftmask in half(a, b, False):
                for k, l, y, rightmask in rhs:
                    if x+y < need:
                        continue
                    ordered += 1
                    # At even length the F_2^2 sum vanishes exactly when
                    # all four totals have equal parity. Thus any permutation
                    # of the four rows preserves the selection condition.
                    if (a == b and i > j) or (b == c and j > k) or (c == d and k > l):
                        continue
                    canonical += 1
                    if leftmask & rightmask:
                        cut += 1
                    else:
                        ids = (i,j,k,l)
                        residual.append(ids)
                        hist[sum(sum(v > 0 for v in shape[h]) for h in ids)] += 1

assert canonical == cut + len(residual)
print("sorted size profiles:", profiles)
print("eligible shapes (rows ordered within equal sizes):", ordered)
print("eligible shapes (equal-size row permutations removed):", canonical)
print("certified for every labeling by cardinality cut:", cut)
print("residual shapes:", len(residual), "by occupied cells:", sorted(hist.items()))
print("residual assignments before any common quotient symmetry:",
      sum(prod(arrangements[i] for i in ids) for ids in residual))
payload = json.dumps([[shape[i] for i in ids] for ids in residual],
                     separators=(",", ":")).encode()
with tempfile.NamedTemporaryFile(prefix="harborth14-residual-", suffix=".json",
                                 delete=False) as f:
    f.write(payload)
    print("regenerated residual file:", f.name)
print("residual SHA256:", hashlib.sha256(payload).hexdigest())
print("first three residuals:", [[shape[i] for i in ids] for ids in residual[:3]])
```
