```python
import numpy as np
from math import prod

# Path matching polynomial: adding weight w gives F_i = F_{i-1} + t*w*F_{i-2}.
def path(weights):
    p = np.zeros((7, len(weights[0])), dtype=np.int16)
    p[0] = 1
    prev = p
    for w in weights:
        nxt = p.copy()
        nxt[1:] = (p[1:] + w * prev[:-1]) % 5
        prev, p = p, nxt
    return prev, p

N = 4**10
survive = [0] * 6
prefix_hist = np.zeros(5, dtype=np.int64)
witness = None
for start in range(0, N, 8192):
    ids = np.arange(start, min(start + 8192, N), dtype=np.int32)
    w = [np.ones(len(ids), dtype=np.int16)]
    w += [(((ids >> (2*j)) & 3) + 1).astype(np.int16)
          for j in range(9, -1, -1)]

    A, F = path(w)       # edges 1..10 and 1..11
    _, B = path(w[1:])   # edges 2..11
    multiplicity = np.zeros(len(ids), dtype=np.int8)
    for a in range(1, 5):
        b = (-F[1] - a) % 5
        ok = b != 0
        survive[0] += int(np.count_nonzero(ok))
        for j in range(2, 7):
            ok &= (F[j] + a*A[j-1] + b*B[j-1]) % 5 == 0
            survive[j-1] += int(np.count_nonzero(ok))
        multiplicity += ok
        hits = np.flatnonzero(ok)
        if hits.size:
            i = hits[0]
            candidate = tuple(int(x[i]) for x in w) + (a, int(b[i]))
            if witness is None or candidate < witness:
                witness = candidate
    prefix_hist += np.bincount(multiplicity, minlength=5)

print("Normalized prefixes:", N)
print("Completions after imposing M_1 through M_j, j=1..6:", survive)
print("Prefixes with exactly 0,1,2,3,4 completions:", prefix_hist.tolist())
assert sum(prefix_hist) == N
assert sum(i*int(n) for i, n in enumerate(prefix_hist)) == survive[-1]
assert survive[-1] % 13 == 0

if witness is not None:
    e = witness
    sums = [0]*7
    for mask in range(1 << 13):
        if mask & (mask << 1) or ((mask & 1) and (mask & (1 << 12))):
            continue
        sums[mask.bit_count()] += prod(e[i] for i in range(13) if mask >> i & 1)
    print("Weights:", e)
    print("Independent subset sums M_1..M_6 over integers:", sums[1:])
    assert all(v % 5 == 0 for v in sums[1:])

    h = [1]
    for x in e[:-1]:
        h.append(pow(x*h[-1], -1, 5))
    C = -e[-1]*h[-1] % 5
    word = h + [(-x * (pow(C, -1, 5) if i % 2 == 0 else C)) % 5
                for i, x in enumerate(h)]
    print("Alternating increments, left first:", word[:13], word[13:])

    L, R = [0]*23, [0]*23
    vertices = []
    for step, d in enumerate(word):
        left = step % 2 == 0
        moved, fixed = (L, R) if left else (R, L)
        moved[0] = (moved[0] + d) % 5
        for i in range(2, 23):
            rhs = R[0]*L[i-2] if i % 4 in (2, 3) else L[0]*R[i-2]
            moved[i] = (rhs - fixed[i]) % 5
            if left and i == 2:
                L[1] = L[2]
        vertices.append(tuple(moved))

    residuals = []
    for j in range(26):
        v, u = vertices[j], vertices[(j+1) % 26]
        l, r = (v, u) if j % 2 == 0 else (u, v)
        assert l[1] == l[2] and r[1] == 0
        for i in range(2, 23):
            rhs = r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]
            residuals.append((l[i] + r[i] - rhs) % 5)
    closed = L == R == [0]*23
    distinct = len({(j % 2, v) for j, v in enumerate(vertices)})
    print("Returned to zero edge:", closed, "distinct vertices:", distinct)
    print("Cyclic incidence residual histogram (0..4):",
          [residuals.count(i) for i in range(5)])
    assert closed and distinct == 26 and residuals == [0]*546
```
