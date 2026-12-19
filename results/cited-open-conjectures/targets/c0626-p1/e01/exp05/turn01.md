```python
from itertools import combinations_with_replacement, product
from collections import Counter
import numpy as np

# Every ordered twist is represented: the two positive indices can be
# interchanged, as can the two negative indices, without changing any count.
pairs = list(combinations_with_replacement(range(3), 2))
types = [p + q for p in pairs for q in pairs]
s = (1, 1, -1, -1)
m = len(types)
M = np.zeros((m, 5, 3, 3), dtype=np.int32)
for t, b in enumerate(types):
    for mask in range(16):
        J = [j for j in range(4) if mask >> j & 1]
        M[t, len(J), -sum(s[j] for j in J) % 3,
          sum(b[j] for j in J) % 3] += 1
assert np.all(M.sum(axis=(1, 2, 3)) == 16)

# Exactly [z^15] tr((ABC)^2 E). All counts fit int32: the core has 28 terms.
end = M.transpose(0, 1, 3, 2).reshape(m, 45).T.copy()
survivors = []
positive_min = None
positive_max = 0
for a in range(m):
    AB = np.zeros((m, 9, 3, 3), dtype=np.int32)
    for i, j in product(range(5), repeat=2):
        AB[:, i+j] += M[a, i] @ M[:, j]
    P = np.zeros((m, m, 13, 3, 3), dtype=np.int32)
    for i, j in product(range(9), range(5)):
        P[:, :, i+j] += AB[:, None, i] @ M[None, :, j]
    Q = np.zeros((m, m, 5, 3, 3), dtype=np.int32)
    for e in range(5):
        d = 15-e
        for i in range(max(0, d-12), min(d, 12)+1):
            Q[:, :, e] += P[:, :, i] @ P[:, :, d-i]
    N = Q.reshape(m*m, 45) @ end
    for bc, e in np.argwhere(N == 0):
        b, c = divmod(int(bc), m)
        survivors.append((a, b, c, int(e)))
    pos = N[N > 0]
    if pos.size:
        v = int(pos.min())
        positive_min = v if positive_min is None else min(positive_min, v)
        positive_max = max(positive_max, int(pos.max()))

pure = {i for i, b in enumerate(types) if all((x-b[0]*y) % 3 == 0 for x, y in zip(b, s))}
print("ABCABCE: total cores, zero N15, positive N15 range:",
      m**4, len(survivors), (positive_min, positive_max))
print("survivors by number of nonproportional letters among A,B,C,E:",
      sorted(Counter(sum(i not in pure for i in q) for q in survivors).items()))

# Independent indexed-subset DP in the group. dp[d,x] counts d-subsets
# of the core with sum x; appending w adds exactly dp[14,-w] to N15.
def core_dp(q):
    a, b, c, e = q
    word = (a, b, c, a, b, c, e)
    dp = np.zeros((16,) + (3,)*7, dtype=np.int32)
    dp[(0,)*8] = 1
    used = 0
    for i, t in enumerate(word):
        for sj, bj in zip(s, types[t]):
            h = min(used+1, 15)
            dp[1:h+1] += np.roll(dp[:h], (sj, bj), axis=(1+i, 1+(i+1)%7))
            used += 1
    return dp

checked = 0
repair_min = repair_max = None
attainer = None
for q in survivors[:2500]:
    dp = core_dp(q)
    assert dp[(15,) + (0,)*7] == 0
    row = dp[14]
    lo, hi = int(row.min()), int(row.max())
    if repair_min is None or lo < repair_min:
        repair_min = lo
        x = tuple(map(int, np.unravel_index(row.argmin(), row.shape)))
        attainer = ([types[i] for i in q], tuple(-v % 3 for v in x))
    repair_max = hi if repair_max is None else max(repair_max, hi)
    checked += 1
    if lo == 0:
        break
print("surviving cores checked against every w:", checked, "of", len(survivors))
print("range of indexed 14-term repair counts:", repair_min, repair_max)
print("minimum attained by (A,B,C,E), w:", attainer)
```
