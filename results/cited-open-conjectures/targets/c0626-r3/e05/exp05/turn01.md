```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

X = range(16)
def q(x):
    return ((x & (x >> 1) & 1) ^ ((x >> 2) & (x >> 3) & 1))

six = {s for s in combinations(range(1, 16), 6)
       if all(any((a & x).bit_count() % 2 for a in s) for x in range(1, 16))}
assert len(six) == 4900

# Linear permutations of the columns preserving q exactly. Their duals
# permute character choices, while the column permutations permute profiles.
duals = []
for b in permutations([v for v in range(1, 16) if q(v) == 0], 4):
    image = [0]
    for v in b:
        image += [x ^ v for x in image]
    if len(set(image)) == 16 and all(q(image[x]) == q(x) for x in X):
        duals.append(tuple(sum((((a & v).bit_count() % 2) << j)
                               for j, v in enumerate(b)) for a in X))
assert len(set(duals)) == 72

H = np.array([[1 + ((a & x).bit_count() % 2) for x in X] for a in X],
             dtype=np.int16)
Q = np.array([1 + q(x) for x in X], dtype=np.int16)
coeff = np.array(list(product(range(3), repeat=8)), dtype=np.int16)
def matrix(s):
    return np.vstack((H[[0, *s]], Q))

def length15(A):
    R = A.copy()
    piv = []
    for j in X:
        r = len(piv)
        nz = np.flatnonzero(R[r:, j])
        if not len(nz):
            continue
        i = r + int(nz[0])
        R[[r, i]] = R[[i, r]]
        R[r] = (R[r] * R[r, j]) % 3
        t = R[:, j].copy()
        t[r] = 0
        R = (R - t[:, None] * R[r]) % 3
        piv.append(j)
        if len(piv) == 8:
            break
    assert len(piv) == 8
    free = [j for j in X if j not in piv]
    B = np.zeros((8, 16), dtype=np.int16)
    B[:, free] = np.eye(8, dtype=np.int16)
    B[:, piv] = -R[:, free].T % 3
    assert not np.any((A @ B.T) % 3)
    C = (coeff @ B) % 3
    return C[C.sum(axis=1) == 15].astype(np.int64)

double_single = list(permutations(X, 2))
triples = list(combinations(X, 3))
pairs = list(combinations(X, 2))
pi, pj = np.array(pairs).T
di, dj = np.array(double_single).T
pair_id = {p: i for i, p in enumerate(pairs)}
ti = np.array([pair_id[i, j] for i, j, k in triples])
tk = np.array([k for i, j, k in triples])

def indexed_counts(C):
    # At full multiplicity two, c contributes w indexed selections.
    # Deleting one copy at j multiplies w by (2-c_j)/2;
    # deleting both copies at i multiplies it by [c_i=0].
    w = 1 << (C == 1).sum(axis=1)
    r = 2 - C
    wr = w[:, None] * r
    a = ((C == 0).T @ wr)[di, dj]
    b = ((r[:, pi] * r[:, pj]).T @ wr)[ti, tk]
    assert np.all(a % 2 == 0) and np.all(b % 8 == 0)
    return np.concatenate((a // 2, b // 8))

def profile(idx):
    m = [2] * 16
    if idx < len(double_single):
        i, j = double_single[idx]
        m[i], m[j] = 0, 1
    else:
        for i in triples[idx - len(double_single)]:
            m[i] = 1
    assert sum(m) == 29
    return tuple(m)

hist = [Counter(), Counter()]
best = [None, None]
kernel_hist = Counter()
seen = set()
reps = 0
for s in sorted(six):
    if s in seen:
        continue
    orbit = {tuple(sorted(d[a] for a in s)) for d in duals}
    assert orbit <= six and not (orbit & seen)
    seen.update(orbit)
    reps += 1
    C = length15(matrix(s))
    kernel_hist[len(C)] += len(orbit)
    counts = indexed_counts(C)
    for h, (lo, hi) in enumerate(((0, 240), (240, 800))):
        vals = counts[lo:hi]
        for v, f in zip(*np.unique(vals, return_counts=True)):
            hist[h][int(v)] += int(f) * len(orbit)
        idx = lo + int(vals.argmin())
        rec = (int(counts[idx]), s, profile(idx))
        if best[h] is None or rec < best[h]:
            best[h] = rec

assert seen == six
assert [sum(d.values()) for d in hist] == [4900*240, 4900*560]

# Cross-check the two extremal objects by a separate indexed term-by-term DP.
states = np.array(list(product(range(3), repeat=7)), dtype=np.int64)
powers = 3 ** np.arange(6, -1, -1)
def direct(s, m):
    dp = np.zeros((16, 3**7), dtype=np.int64)
    dp[0, 0] = 1
    for g, mult in zip(matrix(s)[1:].T, m):
        src = ((states - g) % 3) @ powers
        for _ in range(mult):
            dp[1:] += dp[:-1, src]
    return int(dp[15, 0])

print("spanning choices, orbits, labelled sequences:", len(six), reps, 4900*800)
print("length-15 kernel vectors: count -> labelled choices:", sorted(kernel_hist.items()))
for h, name in enumerate(("deficits 2+1", "deficits 1+1+1")):
    n, s, m = best[h]
    dp_n = direct(s, m)
    assert n == dp_n
    print(name, "profiles tested, zeros, min N15, max N15, profiles attaining min:",
          sum(hist[h].values()), hist[h][0], n, max(hist[h]), hist[h][n])
    print("minimum example: six masks =", s, "multiplicities at x=0..15 =", m,
          "indexed DP =", dp_n)
```
