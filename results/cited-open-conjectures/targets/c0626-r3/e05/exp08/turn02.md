```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

# Edge 4*i+j is directed from left vertex i to right vertex 4+j.
# Delete coordinate 7 from the incidence vectors.
E = np.zeros((16, 7), dtype=np.int16)
for e in range(16):
    i, j = divmod(e, 4)
    E[e, i] = 1
    if j != 3:
        E[e, 4+j] = -1

def is_tree(edges):
    parent = list(range(8))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for e in edges:
        i, j = divmod(e, 4)
        a, b = root(i), root(4+j)
        if a == b:
            return False
        parent[a] = b
    return True  # seven acyclic edges on eight vertices

trees = [t for t in combinations(range(16), 7) if is_tree(t)]
masks = [sum(1 << e for e in t) for t in trees]
index = {m: k for k, m in enumerate(masks)}
assert len(trees) == 4096
P = list(permutations(range(4)))
actions = []
for a in P:
    for b in P:
        for swap in (False, True):
            actions.append(tuple(1 << (4*b[j]+a[i] if swap else 4*a[i]+b[j])
                                 for i in range(4) for j in range(4)))
# Swapping the two parts reverses all edge signs at once, harmless here.
reps, unseen = [], set(masks)
while unseen:
    m = min(unseen)
    i = index[m]
    orbit = {sum(action[e] for e in trees[i]) for action in actions}
    assert orbit <= unseen
    unseen -= orbit
    reps.append((i, len(orbit)))

p = 3**np.arange(7, dtype=np.int16)
Y = (np.arange(2187)[:, None] // p % 3).astype(np.int16)
length = Y.sum(1).astype(np.int8)
ones = (Y == 1).sum(1).astype(np.int8)
L = np.empty((len(trees), 2187), dtype=np.int8)
O = np.empty_like(L)
for i, t in enumerate(trees):
    u = ((Y @ E[list(t)]) % 3) @ p
    assert np.unique(u).size == 2187
    L[i, u], O[i, u] = length, ones

# At common group sum u, the positive and negative trees each have
# unique coefficient vectors. Their lengths add; their indexed weights multiply.
weight = 2**np.arange(15, dtype=np.int32)
pop = np.array([m.bit_count() for m in range(65536)], dtype=np.int8)
mask_array = np.array(masks)
overlap_total = Counter()
overlap_zero = Counter()
overlap_min = {}
zero_pairs = []
best = None
maximum = 0
for i, mult in reps:
    C = np.empty(len(trees), dtype=np.int32)
    for j in range(0, len(trees), 64):
        s = slice(j, j+64)
        hit = (L[i]+L[s] == 15)
        C[s] = (weight[O[i]+O[s]] * hit).sum(1, dtype=np.int32)
    common = pop[mask_array & masks[i]]
    for k in np.unique(common):
        v = C[common == k]
        overlap_total[int(k)] += mult*len(v)
        overlap_zero[int(k)] += mult*int((v == 0).sum())
        overlap_min[int(k)] = min(overlap_min.get(int(k), 10**9), int(v.min()))
    for j in np.flatnonzero(C == 0):
        zero_pairs.append((i, int(j), mult))
    positive = np.flatnonzero(C > 0)
    if positive.size:
        j = int(positive[np.argmin(C[positive])])
        if best is None or C[j] < best[0]:
            best = (int(C[j]), i, j)
    maximum = max(maximum, int(C.max()))

def indexed_dp(i, j):
    F = np.zeros((16, 2187), dtype=np.int64)
    F[0, 0] = 1
    for g in np.vstack((E[list(trees[i])], -E[list(trees[j])])):
        prev = ((Y-g) % 3) @ p
        for _ in range(2):
            F[1:] = F[1:] + F[:-1][:, prev]
    return F

assert sum(overlap_total.values()) == 4096**2
print("First-tree orbits and labelled ordered pairs:", len(reps), sum(overlap_total.values()))
print("Shared edges: (ordered pairs, pairs missing 15, minimum indexed C15)")
for k in sorted(overlap_total):
    print(k, (overlap_total[k], overlap_zero[k], overlap_min[k]))
c, i, j = best
assert indexed_dp(i, j)[15, 0] == c
print("Smallest positive C15, edge lists:", c, trees[i], trees[j], "; maximum:", maximum)

diag = indexed_dp(0, 0)
assert diag[15, 0] == 0
print("Equal trees: exact C14 range and holes:",
      int(diag[14].min()), int(diag[14].max()), int((diag[14] == 0).sum()))
other = [(i, j, mult) for i, j, mult in zero_pairs if i != j]
print("Unequal zero-core pairs (first-tree reduced, labelled):",
      len(other), sum(mult for _, _, mult in other))
if len(other) <= 1500:
    holes_hist = Counter()
    candidate = None
    for i, j, mult in other:
        F = indexed_dp(i, j)
        assert F[15, 0] == 0
        holes = np.flatnonzero(F[14] == 0)
        holes_hist[len(holes)] += mult
        if holes.size and candidate is None:
            candidate = (trees[i], trees[j], ((-Y[holes[0]]) % 3).tolist())
    print("Unequal zero-core labelled hole histogram:", dict(holes_hist))
    print("First candidate (positive tree, negative tree, appended term):", candidate)
else:
    print("First unequal zero-core examples:", [(trees[i], trees[j]) for i,j,_ in other[:5]])
```
