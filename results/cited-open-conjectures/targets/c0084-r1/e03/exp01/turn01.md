```python
from collections import Counter
import numpy as np

# Dynkin labels of weights; root coefficients are in the simple-root basis.
A = 2 * np.eye(6, dtype=int)
for i, j in [(1, 2), (2, 3), (3, 4), (4, 5), (3, 6)]:
    A[i-1, j-1] = A[j-1, i-1] = -1

def simple(v, i):
    return v - v[i] * A[i]

def act(word, v):
    for i in reversed(word):
        v = simple(v, i-1)
    return v

p = np.array([0, 1, 0, 1, 0, 0])
rho = np.ones(6, dtype=int)
wj = (1, 5, 3, 6, 3)
P, R = [p], [act(wj, rho)]
index = {tuple(p): 0}
words, parents, transitions = [()], [None], []

# Breadth-first paths give minimal representatives u. Track both u*p and
# u*w0(J)*rho; the latter distinguishes the actual maximal lifts in W.
for k, v in enumerate(P):
    row = []
    for i in range(6):
        h = simple(v, i)
        key = tuple(h)
        if key not in index:
            index[key] = len(P)
            P.append(h)
            R.append(simple(R[k], i))
            words.append((i+1,) + words[k])
            parents.append((k, i))
        row.append(index[key])
    transitions.append(row)

P, R, S = map(np.array, (P, R, transitions))
n = len(P)
length = np.array([len(u) + len(wj) for u in words])
fixed = np.all(P == P[:, [4, 3, 2, 1, 0, 5]], axis=1)
F = np.flatnonzero(fixed)
assert (n, len(F), max(length)) == (2160, 96, 36)
assert np.array_equal(fixed, np.all(R == R[:, [4, 3, 2, 1, 0, 5]], axis=1))

# D[w,x]: the coset of x occurs among the subwords of a reduced word
# for the minimal top. Appending w0(J) fills each such coset entirely.
D = np.zeros((n, n), dtype=bool)
D[0, 0] = True
for k in range(1, n):
    a, i = parents[k]
    D[k] = D[a] | D[a, S[:, i]]
for i in range(6):
    for k in np.flatnonzero(length[S[:, i]] < length):
        a = S[k, i]
        assert np.array_equal(D[k], D[a] | D[a, S[:, i]])

roots = list(map(tuple, np.eye(6, dtype=int)))
seen = set(roots)
for b in roots:
    b = np.array(b)
    for i, pairing in enumerate(A @ b):
        h = b.copy()
        h[i] -= pairing
        key = tuple(h)
        if key not in seen:
            seen.add(key)
            roots.append(key)
B = sorted(b for b in roots if min(b) >= 0)
assert len(roots) == 72 and len(B) == 36

# dest[x,t] is a coset. actual[x,t] tests equality in W, not just
# equality of cosets, between t*x and the maximal lift of dest[x,t].
dest = np.empty((n, 36), dtype=int)
actual = np.empty((n, 36), dtype=bool)
for j, root in enumerate(B):
    b = np.array(root)
    alpha = b @ A
    h = P - (P @ b)[:, None] * alpha
    dest[:, j] = [index[tuple(v)] for v in h]
    r = R - (R @ b)[:, None] * alpha
    actual[:, j] = np.all(r == R[dest[:, j]], axis=1)
assert np.all((dest == np.arange(n)[:, None]).sum(axis=1) == 5)

def word(k):
    return ''.join(map(str, words[k] + wj))

def square(x):
    return [x, S[x, 1], S[x, 3], S[S[x, 3], 1]]

seed = index[tuple(act((3, 1, 5, 2, 4) * 2, p))]
sq = square(0)
assert all(D[seed, sq])
assert all(np.array_equal(act(u, R[0]), R[k])
           for u, k in zip([(), (2,), (4,), (2, 4)], sq))
print("SEED", {"top_word": word(seed), "top_length": int(length[seed]),
               "square_words": [word(k) for k in sq],
               "degrees": D[seed, dest[sq]].sum(axis=1).tolist(),
               "cosets_in_lower_interval": int(D[seed].sum())})

stats, detector_hist, square_hist = Counter(), Counter(), Counter()
example = candidate = None
for w in F:
    low = D[w]
    degree = low[dest].sum(axis=1)
    positive = low & (degree > length[w])
    assert degree[w] == length[w] and np.all(degree[low] >= length[w])
    for x in F[low[F]]:
        stats["comparable_fixed_pairs"] += 1
        sq = square(x)
        if (all(low[sq]) and
            np.array_equal(length[sq] - length[x], [0, 1, 1, 2])):
            stats["upward_24_squares"] += 1
            q0, q2, q4, q24 = map(int, degree[sq] - length[w])
            assert q2 == q4
            if q0 == 0 and q24 > 0:
                square_hist[q2, q24] += 1
        if degree[x] != length[w]:
            continue
        stats["zero_starts"] += 1
        # Any full-group witness lifts to a maximal witness above x with
        # the same degree (Lemma 6.1); the lift is not required to be fixed.
        witnesses = np.flatnonzero(positive & D[:, x])
        if not len(witnesses):
            continue
        stats["zero_with_positive_above"] += 1
        y = dest[x]
        up = low[y] & (length[y] > length[x])
        assert np.all(D[y[up], x])
        det = np.flatnonzero(up & actual[x] & positive[y])
        detector_hist[len(det)] += 1
        if np.any(up & ~actual[x] & positive[y]):
            stats["lost_at_least_one_positive_neighbor"] += 1
        if not np.any(fixed[witnesses]):
            stats["no_fixed_witness"] += 1
        if len(det) and not np.any(fixed[y[det]]):
            stats["only_nonfixed_detectors"] += 1
        z = witnesses[0]
        if len(det):
            key = (bool(np.any(fixed[y[det]])), len(det), int(length[w]), int(length[x]))
            if example is None or key < example[0]:
                example = (key, {
                    "x,w,z": [word(k) for k in (x, w, z)],
                    "length_w": int(length[w]),
                    "degree_x,z": [int(degree[k]) for k in (x, z)],
                    "all_maximal_detectors_(root,word,degree,fixed)": [
                        (tuple(map(int, B[j])), word(y[j]), int(degree[y[j]]),
                         bool(fixed[y[j]])) for j in det]})
        else:
            stats["counterexamples"] += 1
            if candidate is None:
                # A bit is set precisely when its left reflection contributes
                # to d_w; root order is lexicographic on positive-root tuples.
                def cert(k):
                    mask = sum(1 << int(j) for j in np.flatnonzero(low[dest[k]]))
                    return (word(k), int(length[k]), int(degree[k]), hex(mask))
                candidate = {"w,x,z": [cert(k) for k in (w, x, z)],
                             "all_upward_maximal_neighbors": [
                                 (tuple(map(int, B[j])), cert(y[j]))
                                 for j in np.flatnonzero(up & actual[x])]}

print("COUNTS", dict(stats))
print("SURVIVING_DETECTOR_HISTOGRAM", sorted(detector_hist.items()))
print("ZERO_START_POSITIVE_DOUBLE_SQUARES_(intermediate_defect,double_defect)",
      sorted(square_hist.items()))
print("DETECTED_EXAMPLE", None if example is None else example[1])
print("COUNTEREXAMPLE", candidate)
```
