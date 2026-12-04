```python
import itertools as it
import math
import os
import tempfile
from collections import Counter
import numpy as np

T = math.comb(17, 9)
U = [(1, s) for s in range(9)] + [(s, 1) for s in (0, 3, 6)]
contributions = Counter()
for x, y in it.product(range(9), repeat=2):
    vals = [a*x + b*y for a, b in U]
    w = 9*sum(v % 9 == 0 for v in vals) - 2*sum(v % 3 == 0 for v in vals)
    assert w == (84 if (x, y) == (0, 0) else 3)
    contributions[w] += 1

perms = [(a*np.arange(9) + b) % 9
         for a in (1, 2, 4, 5, 7, 8) for b in range(9)]
weights = np.array([10**i for i in reversed(range(9))], dtype=np.int32)
bars = it.combinations(range(25), 8)
reps = []
while block := list(it.islice(bars, 40000)):
    b = np.array(block, dtype=np.int16)
    h = np.diff(b, axis=1, prepend=np.int16(-1), append=np.int16(25)) - 1
    m = h.max(axis=1)
    h = h[(m <= 9) & (h[:, 0] == m)]
    code = h @ weights
    for p in perms[1:]:
        keep = (h[:, p] @ weights) <= code
        h, code = h[keep], code[keep]
    reps.append(h)
H = np.concatenate(reps)
stab = sum(np.all(H == H[:, p], axis=1).astype(np.int32) for p in perms)
orbit = 54 // stab
assert np.all(orbit * stab == 54)
assert int(orbit.sum()) == math.comb(25, 8) - 9*math.comb(15, 8)
assert len(np.unique(H @ weights)) == len(H)

def projection_counts(h):
    B = len(h)
    dp = np.zeros((B, 10, 9), dtype=np.int32)
    dp[:, 0, 0] = 1
    for j in range(9):
        for k in range(1, int(h[:, j].max()) + 1):
            idx = np.flatnonzero(h[:, j] >= k)
            dp[idx, 1:] += np.roll(dp[idx, :-1], j, axis=2)
    assert np.all(dp[:, 9].sum(axis=1) == T)
    return dp[:, 9, 0], dp[:, 9, ::3].sum(axis=1, dtype=np.int32)

P, Q = np.concatenate([np.column_stack(projection_counts(H[i:i+1000]))
                       for i in range(0, len(H), 1000)]).T
S = 9*P - 2*Q
R = np.prod(np.array([math.comb(9, j) for j in range(10)],
                     dtype=np.int64)[H], axis=1)
low = np.flatnonzero(S <= 3*T//12)
order = sorted(map(int, low), key=lambda i: (int(R[i]), tuple(-H[i])))
path = os.path.join(tempfile.mkdtemp(prefix="harborth9_"), "profiles.npz")
np.savez_compressed(path, H=H, P=P, Q=Q, S=S, R=R, orbit=orbit, order=order)

print("incidence contributions:", sorted(contributions.items()), "T:", T)
print("file:", path)
print("all profiles, classes:", int(orbit.sum()), len(H))
print("low profiles, classes:", int(orbit[low].sum()), len(low))
print("low classes by largest bin:", sorted(Counter(map(int, H[low, 0])).items()))
print("low score range:", int(S[low].min()), int(S[low].max()))
print("first classes by point realizations; h P Q score realizations orbit:")
for i in order[:30]:
    print("".join(map(str, H[i])), P[i], Q[i], S[i], R[i], orbit[i])
```
