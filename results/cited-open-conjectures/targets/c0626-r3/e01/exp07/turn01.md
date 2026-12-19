```python
import itertools as it
import math
import numpy as np

# Exhaust C4^3 + C2. The upper-left 3x3 block must be invertible
# mod 2, the last column above the diagonal is even, and M[3,3]=1.
bits = list(it.product(range(2), repeat=3))
perms = list(it.permutations(range(3)))
orbits = {}
for rows in it.product(bits[1:], repeat=3):
    a, b, c = rows
    det = (a[0]*(b[1]*c[2]-b[2]*c[1])
           - a[1]*(b[0]*c[2]-b[2]*c[0])
           + a[2]*(b[0]*c[1]-b[1]*c[0]))
    if det % 2:
        # Both coordinate permutations preserve U and the target count.
        rep = min(tuple(sorted(tuple(r[j] for j in p) for r in rows))
                  for p in perms)
        orbits[rep] = orbits.get(rep, 0) + 1
assert sum(orbits.values()) == 168

n = (4, 4, 4, 2)
Y = np.array(list(it.product(*map(range, n))), dtype=np.int16)
sy = Y.sum(1, dtype=np.int16)
choose = np.array([1, 3, 3, 1], dtype=np.int16)
wy = choose[Y[:, :3]].prod(1, dtype=np.int16)
lifts = np.array(list(it.product(range(2), repeat=4)), dtype=np.int16)
short = np.array([(*r, 1) for r in bits], dtype=np.int16)
lowest, highest, zeros, tested, nm = 10**9, -1, 0, 0, 0

for rep, multiplicity in orbits.items():
    long = [np.array((*r, 0), dtype=np.int16) + 2*lifts for r in rep]
    counts = np.zeros((16, 16, 16, 8), dtype=np.int32)
    for alpha, beta in it.product(range(2), repeat=2):
        Z = (Y + beta).T
        x0, x1, x2 = [(-alpha - R @ Z) % 4 for R in long]
        x3 = (-alpha - short @ Z) % 2
        base = (sy + alpha + beta + x0[:, None, None, :]
                + x1[None, :, None, :] + x2[None, None, :, :])
        w = (wy * choose[x0][:, None, None, :]
             * choose[x1][None, :, None, :] * choose[x2][None, None, :, :])
        for j in range(8):
            counts[..., j] += np.sum(w, axis=-1, dtype=np.int32,
                                     where=(base + x3[j] == 12))
    lo = int(counts.min())
    highest = max(highest, int(counts.max()))
    zeros += multiplicity * int(np.count_nonzero(counts == 0))
    tested += multiplicity * counts.size
    if lo < lowest:
        lowest, nm = lo, 0
        i, j, k, t = np.unravel_index(counts.argmin(), counts.shape)
        best = np.stack((long[0][i], long[1][j], long[2][k], short[t]))
    if lo == lowest:
        nm += multiplicity * int(np.count_nonzero(counts == lo))

# Independent indexed-subset recurrence for the reported extremizer.
U = [e for i, e in enumerate(np.eye(4, dtype=int)) for _ in range(n[i]-1)]
U.append(np.ones(4, dtype=int))
S = U + [(best @ e) % n for e in U]
dp = np.zeros((13, *n), dtype=np.int64)
dp[0, 0, 0, 0, 0] = 1
for g in S:
    dp[1:] += np.roll(dp[:-1], tuple(g), axis=(1, 2, 3, 4))
assert int(dp[12, 0, 0, 0, 0]) == lowest
assert tested == 168 * 16**3 * 8
print("group", n, "length", len(S), "target", 12, "automorphisms", tested,
      "N12=0", zeros, "min", lowest, "attaining_min", nm, "max", highest)
print("minimizing M (rows)", best.tolist(), "indexed-DP check", lowest)
```
