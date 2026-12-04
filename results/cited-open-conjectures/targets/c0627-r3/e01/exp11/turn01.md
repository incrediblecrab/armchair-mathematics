```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np
from scipy.sparse import csr_matrix

# A and D are not specified entrywise. Test every ordinary 3x3 matrix
# of total capacity 15, and every labeled closing tree with capacity 2
# on each of its five edges. Thus every sequence has length 25.
H = [(a, b, (-a-b) % 3) for a, b in product(range(3), repeat=2)]
cols = [(a, b, (1-a-b) % 3) for a, b in product(range(3), repeat=2)]
twists = {}
for c in product(cols, repeat=3):
    U = np.array(c, dtype=np.int64).T
    a, b, c1 = U.tolist()
    det = sum(a[i]*(b[(i+1)%3]*c1[(i+2)%3]-b[(i+2)%3]*c1[(i+1)%3])
              for i in range(3))
    if det % 3:
        v = (np.array(H) @ U.T) % 3
        p = tuple(3*v[:, 0] + v[:, 1])
        if p not in twists:
            twists[p] = [U.tolist(), 0]
        twists[p][1] += 1
assert len(twists) == 48 and {n for _, n in twists.values()} == {9}

@lru_cache(None)
def choices(b):
    x = np.indices(tuple(n+1 for n in b), dtype=np.int16).reshape(9, -1)
    s = x.sum(axis=0)
    valid = (s % 3 == 0)
    x = x[:, valid]
    w = np.ones(x.shape[1], dtype=np.int64)
    for n, row in zip(b, x):
        w *= np.array([comb(n, j) for j in range(n+1)], dtype=np.int64)[row]
    return x, s[valid]//3, w

def table(b):
    x, d, w = choices(tuple(sorted(b)))
    x = x[np.argsort(np.argsort(b, kind="stable"))]
    row = 3*((x[0]+x[1]+x[2])%3) + (x[3]+x[4]+x[5])%3
    col = 3*((x[0]+x[3]+x[6])%3) + (x[1]+x[4]+x[7])%3
    t = np.zeros(486, dtype=np.int64)
    np.add.at(t, 81*d + 9*row + col, w)
    t = t.reshape(6, 9, 9)
    assert t.sum(axis=(1,2)).tolist() == [comb(sum(b), 3*j) for j in range(6)]
    return t

def is_tree(edges):
    reach = {0}
    for _ in range(5):
        for e in edges:
            i, j = e//3, 3+e%3
            if i in reach or j in reach:
                reach.update((i,j))
    return len(reach) == 6

readouts, examples, mult = {}, [], []
for edges in combinations(range(9), 5):
    if not is_tree(edges):
        continue
    D = tuple(2*int(i in edges) for i in range(9))
    td = table(D)
    for p, (U, n) in twists.items():
        w = td[::-1][:, list(p), :].transpose(0, 2, 1).copy()
        key = w.tobytes()
        if key not in readouts:
            readouts[key] = len(mult)
            examples.append((D, U))
            mult.append(0)
        mult[readouts[key]] += n
assert sum(mult) == 81*432
W = csr_matrix(np.stack([np.frombuffer(k, dtype=np.int64) for k in readouts]))
mult = np.array(mult, dtype=np.int64)

# Row and column relabeling of A permutes the tested (D,U) pairs.
P = list(permutations(range(3)))
rows = [[(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)] for n in range(16)]
def ordinary_reps():
    for s in range(16):
        for t in range(16-s):
            for a,b,c in product(rows[s],rows[t],rows[15-s-t]):
                if not a <= b <= c:
                    continue
                R = (a,b,c)
                orbit = {tuple(sorted(tuple(r[i] for i in p) for r in R)) for p in P}
                if R == min(orbit):
                    yield a+b+c, len(orbit)*len(set(permutations(R)))

lo, hi = 10**9, -1
lo_ex = hi_ex = None
nrep = nA = zeros = 0
batch = []
def evaluate(batch):
    global lo, hi, lo_ex, hi_ex, nrep, nA, zeros
    X = np.ascontiguousarray(np.stack([table(A).ravel() for A,_ in batch], axis=1))
    counts = W @ X
    sizes = np.array([s for _,s in batch], dtype=np.int64)
    zeros += int((mult @ (counts == 0)) @ sizes)
    nrep += len(batch)
    nA += int(sizes.sum())
    for minimum in (True, False):
        ix = np.argmin(counts) if minimum else np.argmax(counts)
        i,j = np.unravel_index(ix, counts.shape)
        v = int(counts[i,j])
        if minimum and v < lo:
            lo, lo_ex = v, (batch[j][0], *examples[i])
        if not minimum and v > hi:
            hi, hi_ex = v, (batch[j][0], *examples[i])

for obj in ordinary_reps():
    batch.append(obj)
    if len(batch) == 96:
        evaluate(batch)
        batch = []
if batch:
    evaluate(batch)
assert nA == comb(23,8)

# Independent indexed-subsequence DP in C_3^5: each six-coordinate
# term has coordinate sum zero, so deleting its last coordinate is faithful.
def direct(A,D,U):
    E = np.eye(3, dtype=int)
    U = np.array(U)
    dp = np.zeros((16,3,3,3,3,3), dtype=np.int64)
    dp[0,0,0,0,0,0] = 1
    for B, closing in [(A, False),(D, True)]:
        for h,n in enumerate(B):
            i,j = divmod(h,3)
            g = np.r_[E[j], -E[i]] if closing else np.r_[-E[i], U[:,j]]
            for _ in range(n):
                dp[1:] += np.roll(dp[:-1], tuple(g[:5]), axis=(1,2,3,4,5))
    return int(dp[15,0,0,0,0,0])

print("ordinary labeled matrices, orbit reps:", nA, nrep)
print("labeled closing trees, full twists, induced actions:", 81, 432, len(twists))
print("parameter triples, zero coefficients:", nA*int(mult.sum()), zeros)
for label, v, ex in [("min",lo,lo_ex),("max",hi,hi_ex)]:
    check = direct(*ex)
    assert check == v
    print(label, v, "direct N15", check, "A,D (row-major),U:", ex)

A = (1,2,2, 2,1,2, 2,2,1)
D = (2,2,0, 0,2,2, 0,0,2)
ta, td = table(A), table(D)
hist = Counter()
for p,(U,n) in twists.items():
    hist[int((ta * td[::-1][:,list(p),:].transpose(0,2,1)).sum())] += n
print("diagonal-one ordinary matrix, staircase closing tree: N15 -> #full twists", sorted(hist.items()))
```
