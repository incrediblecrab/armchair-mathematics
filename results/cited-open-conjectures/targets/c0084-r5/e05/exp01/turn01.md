```python
import numpy as np
from collections import Counter
from functools import lru_cache

A = 2 * np.eye(6, dtype=int)
for i, j in [(1, 3), (3, 4), (4, 5), (5, 6), (2, 4)]:
    A[i-1, j-1] = A[j-1, i-1] = -1
J = (0, 2, 3, 5)
def simple(v, i):  # fundamental-weight coordinates
    return v - v[i] * A[i]

roots = set(map(tuple, np.eye(6, dtype=int)))
queue = list(roots)
for b in queue:
    v = np.array(b)
    for i, k in enumerate(A @ v):
        u = v.copy()
        u[i] -= k
        t = tuple(u)
        if t not in roots:
            roots.add(t)
            queue.append(t)
B = np.array(sorted((b for b in roots if min(b) >= 0), key=lambda b: (sum(b), b)))
assert len(roots) == 72 and len(B) == 36

# A regular weight identifies actual products, not just their cosets.
rhoJ = np.ones(6, dtype=int)
jword = ""
while any(rhoJ[i] > 0 for i in J):
    i = next(i for i in J if rhoJ[i] > 0)
    rhoJ = simple(rhoJ, i)
    jword = str(i+1) + jword
assert len(jword) == 7

lam = np.array([0, 1, 0, 0, 1, 0])
weights, regular, words, parents = [lam], [rhoJ], [jword], [None]
index = {tuple(lam): 0}
for x, v in enumerate(weights):
    for i in range(6):
        u = simple(v, i)
        k = tuple(u)
        if k not in index:
            index[k] = len(weights)
            weights.append(u)
            regular.append(simple(regular[x], i))
            words.append(str(i+1) + words[x])
            parents.append((x, i))
V, H = np.array(weights), np.array(regular)
N = len(V)
assert N == 1080
L = np.array(list(map(len, words)))
P = np.array([[index[tuple(simple(v, i))] for i in range(6)] for v in V])
BV = V @ B.T
BH = H @ B.T
root_weights = B @ A
RV = V[:, None, :] - BV[:, :, None] * root_weights
R = np.array([[index[tuple(u)] for u in row] for row in RV])
RH = H[:, None, :] - BH[:, :, None] * root_weights
maximal = np.all(RH == H[R], axis=2)
up = BH > 0
assert np.array_equal((BH < 0).sum(axis=1), L)
assert np.all((R == np.arange(N)[:, None]).sum(axis=1) == 7)
assert np.all(np.sign(L[R] - L[:, None]) == np.sign(BV))
assert np.array_equal(up, BV > 0)
DL = (H < 0) @ (1 << np.arange(6))

# Subword recursion: the suffix w_0(J) acts trivially on lambda,
# even when only a subword of that suffix is selected.
lower = np.zeros((N, N), dtype=bool)
lower[0, 0] = True
for w in range(1, N):
    v, i = parents[w]
    lower[w] = lower[v] | lower[v, P[:, i]]
# Cross-check order using oriented quotient reflection edges.
closure = np.eye(N, dtype=bool)
for w in range(N):
    pred = R[w, L[R[w]] < L[w]]
    if len(pred):
        closure[w] |= closure[pred].any(axis=0)
assert np.array_equal(lower, closure)

@lru_cache(None)
def orbits(mask):
    labels = np.full(N, -1, dtype=int)
    K = [i for i in range(6) if mask & (1 << i)]
    for x in range(N):
        if labels[x] >= 0:
            continue
        labels[x] = x
        todo = [x]
        for v in todo:
            for i in K:
                u = P[v, i]
                if labels[u] < 0:
                    labels[u] = x
                    todo.append(u)
    return labels

counts, hist, rejected_hist, gap_hist = Counter(), Counter(), Counter(), Counter()
top_hits = set()
best_key = sample = None
for w, inside in enumerate(lower):
    degree = inside[R].sum(axis=1)
    assert degree[w] == L[w] and np.all(degree[inside] >= L[w])
    assert np.array_equal((inside[R] & up).sum(axis=1)[inside], degree[inside] - L[inside])
    K = int(DL[w])
    for i in range(6):
        if K & (1 << i):
            assert np.array_equal(inside, inside[P[:, i]])
            assert np.array_equal(degree, degree[P[:, i]])
    positive = inside & (degree > L[w])
    marked = lower[positive].any(axis=0)
    zero = inside & (degree == L[w])
    decisive = zero & marked
    screen = (DL | K) == 63
    counts["comparable"] += int(inside.sum())
    counts["zero"] += int(zero.sum())
    counts["decisive_before_screen"] += int(decisive.sum())
    counts["screen_comparable"] += int((inside & screen).sum())
    counts["screen_zero"] += int((zero & screen).sum())
    counts["screen_positive_base"] += int((positive & screen).sum())
    counts["screen_decisive"] += int((decisive & screen).sum())
    for x in np.flatnonzero(decisive):
        gap_hist[(63 ^ (int(DL[x]) | K)).bit_count()] += 1
    for x in np.flatnonzero(decisive & screen):
        top_hits.add(w)
        actual_up = up[x] & inside[R[x]]
        eligible = actual_up & maximal[x]
        p = int((eligible & positive[R[x]]).sum())
        rejected = int((actual_up & ~maximal[x] & positive[R[x]]).sum())
        hist[p] += 1
        rejected_hist[rejected] += 1
        orb = orbits(K)
        all_in = bool(np.all(orb[R[x, eligible]] == orb[x]))
        counts["screen_decisive_all_eligible_in_double_coset"] += int(all_in)
        assert not all_in or p == 0
        key = (p, not all_in, int(eligible.sum()), -rejected, L[w], L[x], words[w], words[x])
        if best_key is None or key < best_key:
            zs = np.flatnonzero(positive & lower[:, x])
            assert len(zs) and np.all(orb[zs] != orb[x])
            z = min(zs, key=lambda a: (L[a], words[a]))
            best_key = key
            sample = (x, w, z, degree.copy(), actual_up.copy(), eligible.copy(), all_in)

print("cosets, reflection labels, longest J word:", N, len(B), jword)
print("counts:", dict(counts))
print("decisive by number of missing left descents in union:", sorted(gap_hist.items()))
print("screened decisive tops:", len(top_hits))
print("screened decisive histogram (#positive eligible, pairs):", sorted(hist.items()))
print("screened decisive histogram (#positive rejected, pairs):", sorted(rejected_hist.items()))

def subword(a, b):
    # Return 1-based positions realizing the element a inside the reduced word b.
    v = H[a].copy()
    positions = []
    for pos, ch in enumerate(words[b], 1):
        i = int(ch)-1
        if v[i] < 0:
            positions.append(pos)
            v = simple(v, i)
    assert np.all(v == 1) and len(positions) == L[a]
    return positions

if sample is not None:
    x, w, z, degree, actual_up, eligible, all_in = sample
    print("minimum positive eligible:", best_key[0], "all eligible in double coset:", all_in)
    for name, a in [('x', x), ('w', w), ('z', z)]:
        print(name, words[a], "length", L[a], "full degree", degree[a],
              "left descents", list(np.flatnonzero(H[a] < 0) + 1))
    print("x in z:", subword(x, z), "z in w:", subword(z, w))
    print("all eligible upward products (left root, reduced word, length, full degree):")
    for t in np.flatnonzero(eligible):
        y = R[x, t]
        print("".join(map(str, B[t])), words[y], int(L[y]), int(degree[y]))
    print("all upward products by (eligible, full degree):",
          sorted(Counter((bool(maximal[x,t]), int(degree[R[x,t]]))
                         for t in np.flatnonzero(actual_up)).items()))
    if best_key[0] == 0:
        for name, a in [('x', x), ('z', z)]:
            print(name, "excluded left roots:",
                  ["".join(map(str, B[t])) for t in np.flatnonzero(~lower[w, R[a]])])
```
