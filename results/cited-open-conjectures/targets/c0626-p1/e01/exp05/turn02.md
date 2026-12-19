```python
from itertools import combinations_with_replacement, product
from collections import Counter
import numpy as np

pairs = list(combinations_with_replacement(range(3), 2))
types = [p + q for p in pairs for q in pairs]
s = (1, 1, -1, -1)
m = len(types)
pure = np.array([all((bj-b[0]*sj) % 3 == 0 for bj, sj in zip(b, s))
                 for b in types])
M = np.zeros((m, 5, 3, 3), dtype=np.int32)
for t, b in enumerate(types):
    for mask in range(16):
        J = [j for j in range(4) if mask >> j & 1]
        M[t, len(J), -sum(s[j] for j in J) % 3,
          sum(b[j] for j in J) % 3] += 1

# In ABC (ABC)^(3h) ABC E, choose exactly two terms at every
# inserted site. The remaining seven sites must supply degree 15.
# Every positive restricted coefficient is a witness at rank 7+9h.
bits = (1 << np.arange(9)).reshape(3, 3)
U = ((np.arange(512)[:, None, None] & bits) != 0).astype(np.int32)
def enc(x):
    return ((x != 0)*bits).sum(axis=(-2, -1))
cube = U[enc(U @ U @ U)]
powers = []
seen = {}
state = np.broadcast_to(np.eye(3, dtype=np.int32), U.shape).copy()
while state.tobytes() not in seen:
    seen[state.tobytes()] = len(powers)
    powers.append(state)
    state = (state @ cube != 0).astype(np.int32)
cycle_start = seen[state.tobytes()]
print("restricted insertion: preperiod, period for all 512 carry relations:",
      cycle_start, len(powers)-cycle_start)

end = M.transpose(0, 1, 3, 2).reshape(m, 45).T.copy()
stats = [Counter() for _ in powers]
miss_examples = [[] for _ in powers]
for a in range(m):
    AB = np.zeros((m, 9, 3, 3), dtype=np.int32)
    for i, j in product(range(5), repeat=2):
        AB[:, i+j] += M[a, i] @ M[:, j]
    P = np.zeros((m, m, 13, 3, 3), dtype=np.int32)
    for i, j in product(range(9), range(5)):
        P[:, :, i+j] += AB[:, None, i] @ M[None, :, j]
    K = enc((M[a, 2] @ M[:, 2])[:, None] @ M[None, :, 2])
    for h, table in enumerate(powers):
        PD = P @ table[K][:, :, None]
        Q = np.zeros((m, m, 5, 3, 3), dtype=np.int32)
        for e in range(5):
            d = 15-e
            for i in range(max(0, d-12), min(d, 12)+1):
                Q[:, :, e] += PD[:, :, i] @ P[:, :, d-i]
        N = Q.reshape(m*m, 45) @ end
        assert np.all(N >= 0)
        for bc, e in np.argwhere(N == 0):
            b, c = divmod(int(bc), m)
            pattern = tuple(int(not pure[i]) for i in (a, b, c, int(e)))
            stats[h][pattern] += 1
            if any(pattern) and len(miss_examples[h]) < 8:
                miss_examples[h].append(tuple(types[i] for i in (a,b,c,int(e))))

for h, counts in enumerate(stats):
    print("h =", h, "of", m**4, "failed restricted cores by nonpure pattern:",
          sorted(counts.items()))
    if miss_examples[h]:
        print("first nonpure misses:", miss_examples[h])
```
