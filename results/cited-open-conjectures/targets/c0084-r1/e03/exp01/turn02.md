```python
from collections import Counter
import numpy as np

# Independent audit in the full group: a vertex is w*rho, with rho regular.
adj = [(1,), (0, 2), (1, 3, 5), (2, 4), (3,), (2,)]
rho = (1,) * 6
weights, idx = [rho], {rho: 0}
parent, first, length, rows = [-1], [-1], [0], []
for k, v in enumerate(weights):
    row = []
    for i, neighbors in enumerate(adj):
        h = list(v)
        h[i] = -v[i]
        for j in neighbors:
            h[j] += v[i]
        h = tuple(h)
        if h not in idx:
            idx[h] = len(weights)
            weights.append(h)
            parent.append(k)
            first.append(i)
            length.append(length[k] + 1)
        row.append(idx[h])
    rows.append(row)

L = np.asarray(rows, dtype=np.int32)
ell = np.asarray(length, dtype=np.int16)
n = len(weights)
assert n == 51840 and ell.max() == 36
right = np.empty_like(L)
right[0] = L[0]
# flip[v] = v*w0, a Bruhat order reversal.
flip = np.empty(n, dtype=np.int32)
flip[0] = ell.argmax()
for v in range(1, n):
    p, i = parent[v], first[v]
    right[v] = L[right[p], i]
    flip[v] = L[flip[p], i]
assert np.array_equal(ell[flip], 36 - ell)
maximal = np.all(ell[right[:, [0, 2, 4, 5]]] < ell[:, None], axis=1)
fixed = np.array([a == e and b == d for a, b, c, d, e, f in weights])
F = np.flatnonzero(maximal & fixed)
assert maximal.sum() == 2160 and len(F) == 96

def letters(v):
    while v:
        yield first[v]
        v = parent[v]

def word(v):
    return ''.join(str(i + 1) for i in letters(v)) or 'e'

def show(v):
    if not maximal[v]:
        return word(v)
    u = v
    for i in (0, 4, 2, 5, 2):
        u = right[u, i]
    assert ell[u] == ell[v] - 5
    return word(u) + '|15363'

def lower(v):
    mask = np.zeros(n, dtype=bool)
    mask[0] = True
    for i in reversed(list(letters(v))):
        mask |= mask[L[:, i]]
    return mask

# Enumerate the conjugates of simple reflections as left permutations.
T = [L[:, i] for i in range(6)]
seen = {int(t[0]) for t in T}
for t in T:
    for i in range(6):
        label = int(L[t[L[0, i]], i])
        if label not in seen:
            seen.add(label)
            T.append(L[t[L[:, i]], i])
T = np.stack(T)
assert T.shape == (36, n)
assert np.all((ell[T] < ell).sum(axis=0) == ell)

def element(s):
    v = 0
    for ch in reversed(s):
        v = L[v, int(ch) - 1]
    return v

x0 = element('15363')
seed = element('31524' * 2 + '15363')
sq = [x0, L[x0, 1], L[x0, 3], L[L[x0, 3], 1]]
low = lower(seed)
print("SEED_FULL_GROUP", int(ell[seed]), int(low.sum()),
      low[T[:, sq]].sum(axis=0).tolist())

upper = {int(x): lower(flip[x])[flip] for x in F}
counts, det_hist, exceptions = Counter(), Counter(), []
for w in F:
    low = lower(w)
    deg = low[T].sum(axis=0, dtype=np.int16)
    assert np.all(deg[low] >= ell[w]) and deg[w] == ell[w]
    positive = low & (deg > ell[w])
    for x in F[low[F]]:
        counts["comparable"] += 1
        if deg[x] != ell[w]:
            continue
        counts["zero"] += 1
        witnesses = positive & upper[x]
        if not witnesses.any():
            continue
        counts["positive_above"] += 1
        y = T[:, x]
        up = (ell[y] > ell[x]) & low[y]
        assert np.all(upper[x][y[up]])
        pos_edges = np.flatnonzero(up & positive[y])
        kept = [j for j in pos_edges if maximal[y[j]]]
        det_hist[len(kept)] += 1
        exceptions.append({
            "x,w": [show(x), show(w)],
            "lengths_x,w": [int(ell[x]), int(ell[w])],
            "degree_x": int(deg[x]),
            "positive_witnesses_full,maximal,fixed_maximal": [
                int(witnesses.sum()), int((witnesses & maximal).sum()),
                int((witnesses & maximal & fixed).sum())],
            "all_positive_up_neighbors_(reflection_word,y,degree,maximal)": [
                (word(T[j, 0]), show(y[j]), int(deg[y[j]]), bool(maximal[y[j]]))
                for j in pos_edges],
            "all_upward_maximal_neighbor_degree_histogram":
                sorted(Counter(map(int, deg[y[up & maximal[y]]])).items())
        })

print("FULL_GROUP_COUNTS", dict(counts), "MAXIMAL_DETECTOR_COUNTS", sorted(det_hist.items()))
for case in exceptions:
    print("CASE", case)
```
