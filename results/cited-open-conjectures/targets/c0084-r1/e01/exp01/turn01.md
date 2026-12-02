```python
import numpy as np
from collections import Counter

I = np.eye(8, dtype=np.int64)
G = 2 * I
for i, j in [(1,2), (2,3), (3,4), (4,5), (5,6), (6,7), (3,8)]:
    G[i-1, j-1] = G[j-1, i-1] = -1

def reflection(b):
    return I - np.outer(b, b @ G)

S = np.array([reflection(b) for b in I])
J = [0, 1, 2, 3, 4, 5, 7]  # zero-based
theta = np.array([2, 4, 6, 5, 4, 3, 2, 3])
assert np.array_equal(G @ theta, I[6]) and theta @ G @ theta == 2

# Shortest simple-reflection paths from theta give minimal right-coset lifts.
roots, index, mins, words = [theta], {tuple(theta): 0}, [I], [()]
step, parent = [], [None]
for p, r in enumerate(roots):
    row = []
    for j, v in enumerate(S @ r):
        key = tuple(v)
        if key not in index:
            index[key] = len(roots)
            roots.append(v)
            mins.append(S[j] @ mins[p])
            words.append((j+1,) + words[p])
            parent.append((p, j))
        row.append(index[key])
    step.append(row)

R = np.array(roots)
P = R[np.all(R >= 0, axis=1)]
T = np.array([reflection(b) for b in P])
assert (len(R), len(T)) == (240, 120)

wJ, wordJ = I.copy(), []
while (j := next((j for j in J if np.all(wJ[:, j] >= 0)), None)) is not None:
    wJ = wJ @ S[j]
    wordJ.append(j+1)
assert len(wordJ) == 63
lift = np.array(mins) @ wJ
length = np.all(lift @ P.T <= 0, axis=1).sum(axis=1)
assert np.array_equal(length, [63 + len(a) for a in words])
assert np.all(lift[:, :, J] <= 0)
assert np.array_equal(lift[length.argmax()], -I)

# Project all subwords of a reduced expression onto the highest-root orbit.
# The terminal wJ fixes theta letter by letter. Since the top is maximal,
# every reached coset lies entirely below it.
low = [{0}]
for p, j in parent[1:]:
    low.append(low[p] | {step[v][j] for v in low[p]})

target = np.array([[index[tuple(v)] for v in T @ r] for r in R])
actual = np.all(T[None] @ lift[:, None] == lift[target], axis=(-2, -1))
up = actual & (length[target] > length[:, None])

def in_interval(w):
    return np.array([v in low[w] for v in range(len(R))])

w1 = next(i for i, g in enumerate(lift) if np.array_equal(g, -S[6]))
y = step[0][6]
d1 = in_interval(w1)[target].sum(axis=1)
assert np.array_equal(S[6] @ wJ, lift[y]) and y in low[w1]
assert (length[w1], d1[0], d1[y]) == (119, 119, 120)
print("Table 1: length(w), d(wJ), d(s7 wJ) =", int(length[w1]), int(d1[0]), int(d1[y]))

def prefix_of_w0(w):
    g, removed = -lift[w], []
    while not np.array_equal(g, I):
        j = next(j for j in range(8) if np.all(g[:, j] <= 0))
        g = g @ S[j]
        removed.append(j+1)
    return tuple(reversed(removed))

for k in range(1, 5):
    tops = np.flatnonzero(length == 120-k)
    print("codimension", k, "tops", len(tops))
    for w in tops:
        inside = in_interval(w)
        d = inside[target].sum(axis=1)
        q = d - length[w]
        assert np.all(q[inside] >= 0)
        positive = set(np.flatnonzero(inside & (q > 0)))
        exposed, misses = [], []
        for x in sorted(low[w]):
            if q[x] != 0:
                continue
            witnesses = sorted(z for z in positive if x in low[z])
            if not witnesses:
                continue
            neighbors = target[x, up[x] & inside[target[x]]]
            detectors = [v for v in neighbors if q[v] > 0]
            exposed.append((words[x], len(witnesses), len(detectors)))
            if not detectors:
                z = witnesses[0]
                misses.append((words[x], words[w], words[z]))
                print("HIT: minimal prefixes for x,w,z (append wJ):", misses[-1])
                print("wJ word:", wordJ, "degrees x,w,z:", d[x], d[w], d[z])
                print("all upward maximal neighbors (prefix, degree):",
                      [(words[v], int(d[v])) for v in neighbors])
        print("  w = prefix * w0:", prefix_of_w0(w), "maximal lifts below:", int(inside.sum()))
        print("  defect: multiplicity:", dict(sorted(Counter(map(int, q[inside])).items())))
        print("  zero-defect starts with positive witness (prefix, #witnesses, #detectors):", exposed)
        print("  counterexamples:", len(misses))
```
