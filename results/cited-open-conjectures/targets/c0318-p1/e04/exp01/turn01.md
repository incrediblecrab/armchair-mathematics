```python
from collections import Counter, deque
from functools import cache
from itertools import combinations
from math import comb
import base64
import struct
import zlib
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

n = 11
chords = [(i, j) for i in range(n) for j in range(i + 2, n)
          if (i, j) != (0, n - 1)]
bit = {d: 1 << k for k, d in enumerate(chords)}
rotbit = {bit[i, j]: bit[tuple(sorted(((i + 1) % n, (j + 1) % n)))]
          for i, j in chords}
def rotate(t):
    r = 0
    while t:
        b = t & -t
        r |= rotbit[b]
        t ^= b
    return r

@cache
def triang(i, j):
    if j - i <= 2:
        return (0,)
    return tuple(x | y | bit.get((i, k), 0) | bit.get((k, j), 0)
                 for k in range(i + 1, j)
                 for x in triang(i, k) for y in triang(k, j))

ts = set(triang(0, n - 1))
assert len(chords) == 44 and len(ts) == 4862 and all(t.bit_count() == 8 for t in ts)
remaining = ts.copy()
O = []
for r in sorted(ts):
    if r not in remaining:
        continue
    orbit = [r]
    for _ in range(10):
        orbit.append(rotate(orbit[-1]))
    assert rotate(orbit[-1]) == r and len(set(orbit)) == 11 and set(orbit) <= remaining
    remaining.difference_update(orbit)
    O.append(orbit)
N = len(O)
ear = sum(bit[tuple(sorted(((i - 1) % n, (i + 1) % n)))] for i in range(n))
e = [(o[0] & ear).bit_count() for o in O]
assert not remaining and N == 442 and sum(e) == comb(16, 8) // 9 == 1430
assert all(sum(bool(t & bit[1, 10]) for t in o) == k for o, k in zip(O, e))

U = (1 << n) - 1
def shift(a, s):
    return ((a << s) | (a >> (n - s))) & U
R = [tuple(shift(a, s) for s in range(n)) for a in range(U + 1)]
canon = [min(rr) for rr in R]
def hits(t, o):
    return sum(1 << s for s, u in enumerate(o) if t & u)
D = [hits(o[0], o) for o in O]
assert all(d & 1 and not (d & 2) for d in D)

@cache
def local(d):
    # alpha[m] is the largest intersecting subfamily using only shifts in m.
    alpha = [0] * (U + 1)
    reps = [()]
    for m in range(1, U + 1):
        b = m & -m
        v = b.bit_length() - 1
        rest = m ^ b
        alpha[m] = max(alpha[rest], 1 + alpha[rest & R[d][v]])
        if alpha[m] == m.bit_count() and canon[m] == m:
            reps.append(tuple(s for s in range(n) if (m >> s) & 1))
    return alpha, reps

@cache
def pair_max(d1, d2, h):
    # Simultaneously rotate both chosen shift sets to put the first in reps.
    alpha2 = local(d2)[0]
    best = 0
    for I in local(d1)[1]:
        allowed = U
        for v in I:
            allowed &= R[h][v]
        best = max(best, len(I) + alpha2[allowed])
    return best

M = np.zeros((N, N), dtype=np.int8)
singles, pairs, by_ears = Counter(), Counter(), Counter()
for i, j in combinations(range(N), 2):
    h = hits(O[i][0], O[j])
    # Rotating the cross-hit mask just reindexes the second orbit.
    mx = pair_max(D[i], D[j], canon[h])
    excess = mx - e[i] - e[j]
    assert excess >= 0
    pairs[excess] += 1
    by_ears[min(e[i], e[j]), max(e[i], e[j]), excess == 0] += 1
    M[i, j] = M[j, i] = int(excess == 0)
for i in range(N):
    excess = local(D[i])[0][U] - e[i]
    assert excess >= 0
    singles[excess] += 1
    M[i, i] = int(excess == 0)

fan = sum(bit[0, j] for j in range(2, 10))
fi = next(i for i, o in enumerate(O) if fan in o)
five = [i for i in range(N) if e[i] == 5]
assert all(M[fi, i] for i in five)
print("orbits by ear count:", sorted(Counter(e).items()))
print("singleton excess histogram:", sorted(singles.items()))
print("pair excess histogram:", sorted(pairs.items()))
print("tight pairs / all pairs by ear counts:",
      [(a, b, by_ears[a,b,True], by_ears[a,b,True]+by_ears[a,b,False])
       for a in sorted(set(e)) for b in sorted(set(e)) if a <= b])
print("fan index, five-ear partners, tight partners total:",
      fi, len(five), int(M[fi].sum()))

# A fractional partition is equivalent to a perfect matching of this bipartite
# double cover: a matched arc gives half weight at each endpoint (one on loops).
p = maximum_bipartite_matching(csr_matrix(M), perm_type="column")
size = int((p >= 0).sum())
print("double-cover matching size:", size, "/", N)
def pack(seq):
    return base64.b85encode(zlib.compress(struct.pack("<" + "H"*len(seq), *seq), 9)).decode()
if size == N:
    assert sorted(p.tolist()) == list(range(N)) and all(M[i, j] for i, j in enumerate(p))
    w2 = Counter(tuple(sorted((i, int(j)))) for i, j in enumerate(p))
    coverage2 = [0] * N
    for (i, j), w in w2.items():
        coverage2[i] += w
        coverage2[j] += w
    assert coverage2 == [2] * N
    print("verified bound:", sum(v*k for v, k in zip(coverage2, e)) // 2)
    print("matching permutation, uint16 little-endian / zlib / base85:", pack(p.tolist()))
else:
    inv = {int(j): i for i, j in enumerate(p) if j >= 0}
    left = {i for i, j in enumerate(p) if j < 0}
    queue = deque(sorted(left))
    nbr = set()
    while queue:
        i = queue.popleft()
        for j in np.flatnonzero(M[i]).tolist():
            if j not in nbr:
                nbr.add(j)
                assert j in inv
                if inv[j] not in left:
                    left.add(inv[j])
                    queue.append(inv[j])
    neg, pos = sorted(left - nbr), sorted(nbr - left)
    y = np.zeros(N, dtype=int)
    y[neg], y[pos] = -1, 1
    assert int(y.sum()) == size - N < 0
    assert all(y[i] >= 0 for i in range(N) if M[i, i])
    assert np.all((y[:, None] + y[None, :])[M.astype(bool)] >= 0)
    print("exact separating dual: -1 on", len(neg), "+1 on", len(pos),
          "zero elsewhere; sum", int(y.sum()))
    print("negative by ears:", sorted(Counter(e[i] for i in neg).items()),
          "positive by ears:", sorted(Counter(e[i] for i in pos).items()))
    print("negative indices:", neg)
    print("positive indices:", pos)
```
