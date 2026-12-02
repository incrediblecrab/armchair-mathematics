```python
import numpy as np
from collections import Counter

# Paper numbering: 1-2-3-4-5, with 6 attached to 3.
adj = ((1,), (0, 2), (1, 3, 5), (2, 4), (3,), (2,))
sigma = (4, 3, 2, 1, 0, 5)
units = [tuple(int(i == j) for j in range(6)) for i in range(6)]

def simple(i, v):
    a = list(v)
    a[i] = -v[i] + sum(v[j] for j in adj[i])
    return tuple(a)

roots = set(units)
todo = list(units)
while todo:
    v = todo.pop()
    for i in range(6):
        u = simple(i, v)
        if u not in roots:
            roots.add(u)
            todo.append(u)
pos = sorted(v for v in roots if min(v) >= 0)
roots = pos + [tuple(-a for a in v) for v in pos]
assert len(pos) == 36 and len(set(roots)) == 72
rid = {v: i for i, v in enumerate(roots)}
identity = bytes(range(72))
tables = []
for b in pos:
    ab = [2*b[i] - sum(b[j] for j in adj[i]) for i in range(6)]
    assert sum(a*c for a, c in zip(ab, b)) == 2
    perm = []
    for v in roots:
        k = sum(a*c for a, c in zip(ab, v))
        perm.append(rid[tuple(a-k*c for a, c in zip(v, b))])
    tables.append(bytes.maketrans(identity, bytes(perm)))
sc = [pos.index(v) for v in units]

# Each group element is its permutation of all roots. BFS prepends letters.
elts, words, parent = [identity], [b""], [-1]
index = {identity: 0}
for x, g in enumerate(elts):
    for i, col in enumerate(sc):
        h = g.translate(tables[col])
        if h not in index:
            index[h] = len(elts)
            elts.append(h)
            words.append(bytes([i]) + words[x])
            parent.append(x)

n = len(elts)
assert n == 51840
ids = np.arange(n, dtype=np.int32)
length = np.array(list(map(len, words)), dtype=np.int16)
assert length[-1] == 36 and np.all(length[:-1] <= length[1:])
T = np.empty((n, 36), dtype=np.int32)
for t, tab in enumerate(tables):
    T[:, t] = np.fromiter((index[g.translate(tab)] for g in elts), np.int32, n)
left = T[:, sc].T.copy()
right = np.empty((n, 6), dtype=np.int32)
right[0] = left[:, 0]
auto = np.zeros(n, dtype=np.int32)
for x in range(1, n):
    i, p = words[x][0], parent[x]
    right[x] = left[i, right[p]]
    auto[x] = left[sigma[i], auto[p]]
fixed = auto == ids
assert fixed.sum() == 1152 and np.array_equal(auto[auto], ids)
for i in range(6):
    assert np.array_equal(right[right[:, i], i], ids)
for t in range(36):
    assert np.array_equal(T[T[:, t], t], ids)
assert np.array_equal((length[T] < length[:, None]).sum(axis=1), length)

desc = ((length[right] < length[:, None]) * (1 << np.arange(6))).sum(axis=1)
iscover = length[T] + 1 == length[:, None]
width = int(iscover.sum(axis=1).max())
down = np.where(iscover, T, n)
down.sort(axis=1)
down = down[:, :width].copy()
start = np.searchsorted(length, np.arange(38))
del iscover, elts, index

def ideal(w):
    f = np.zeros(n, dtype=bool)
    f[0] = True
    for i in reversed(words[w]):
        f[left[i, np.flatnonzero(f)]] = True
    return f

def closure(seeds):
    f = np.zeros(n+1, dtype=bool)  # n is the unused padding endpoint
    f[:n] = seeds
    a = np.flatnonzero(seeds)
    if a.size:
        for k in range(int(length[a[-1]]), 0, -1):
            lo, hi = start[k:k+2]
            rows = lo + np.flatnonzero(f[lo:hi])
            f[down[rows].ravel()] = True
    return f[:n]

def word(x):
    return "".join(str(i+1) for i in words[x]) or "e"

# Independent membership check by stripping left descents in a word for v.
def embedding(u, v):
    used = []
    for j, i in enumerate(words[v], 1):
        a = left[i, u]
        if length[a] < length[u]:
            used.append(j)
            u = a
    return used if u == 0 else None

def certificate(x, w, inside, degree, maxima, seeds, marked):
    z = x
    path = [word(z)]
    while not seeds[z]:
        row = T[z]
        z = int(row[(length[row] == length[z]+1) & marked[row]][0])
        path.append(word(z))
    assert embedding(x, z) is not None and embedding(z, w) is not None
    def checked_degree(v):
        d = sum(embedding(int(y), w) is not None for y in T[v])
        assert d == degree[v]
        return d
    eligible = []
    for t, y in enumerate(T[x]):
        y = int(y)
        belongs = embedding(y, w) is not None
        assert belongs == inside[y]
        if belongs and maxima[y] and length[y] > length[x]:
            eligible.append((word(y), checked_degree(y), pos[t]))
    return dict(w=word(w), x=word(x), z=word(z),
                J=[i+1 for i in range(6) if desc[w] & (1 << i)],
                length_w=int(length[w]), ideal_size=int(inside.sum()),
                d_x=checked_degree(x), d_z=checked_degree(z),
                x_in_z=embedding(x,z), z_in_w=embedding(z,w),
                cover_path=path, eligible_word_degree_leftroot=eligible)

stats, jumps = Counter(), Counter()
failure = example = None
best = None
for w in np.flatnonzero(fixed):
    w = int(w)
    k = int(length[w])
    inside = ideal(w)
    vertices = np.flatnonzero(inside)
    degree = np.full(n, -1, dtype=np.int16)
    degree[vertices] = inside[T[vertices]].sum(axis=1)
    assert inside[w] and degree[w] == k and np.all(degree[vertices] >= k)
    J = int(desc[w])
    for i in range(6):
        if J & (1 << i):
            assert np.array_equal(degree[vertices], degree[right[vertices, i]])
    maxima = (desc & J) == J
    sources = inside & maxima
    zero = sources & (degree == k)
    seeds = sources & (degree > k)
    marked = closure(seeds)
    assert not np.any(marked & ~inside)
    xs = np.flatnonzero(zero & marked)
    stats["tops"] += 1
    stats["full_interval_vertices_with_multiplicity"] += len(vertices)
    stats["maximal_pairs"] += int(sources.sum())
    stats["nonfixed_maximal_pairs"] += int((sources & ~fixed).sum())
    stats["zero_pairs"] += int(zero.sum())
    stats["zero_pairs_needing_witness"] += len(xs)
    if not len(xs):
        continue
    stats["tops_needing_witness"] += 1
    yy = T[xs]
    gain = length[yy] - length[xs, None]
    positive_up = (degree[yy] > k) & (gain > 0)
    eligible = positive_up & maxima[yy]
    count = eligible.sum(axis=1)
    minjump = np.where(eligible, gain, 99).min(axis=1)
    only_nonfixed = ~np.any(eligible & fixed[yy], axis=1)
    stats["fixed_sources_needing_witness"] += int(fixed[xs].sum())
    stats["with_ineligible_positive_neighbor"] += int(
        np.any(positive_up & ~maxima[yy], axis=1).sum())
    stats["unique_eligible_positive_neighbor"] += int((count == 1).sum())
    stats["fixed_sources_with_witnesses_but_only_nonfixed"] += int(
        (fixed[xs] & only_nonfixed & (count > 0)).sum())
    stats["counterexamples"] += int((count == 0).sum())
    jumps.update(map(int, minjump[count > 0]))
    if failure is None and np.any(count == 0):
        x = int(xs[np.flatnonzero(count == 0)[0]])
        failure = certificate(x, w, inside, degree, maxima, seeds, marked)
        print("COUNTEREXAMPLE", failure, flush=True)
    for r in np.flatnonzero(count > 0):
        x = int(xs[r])
        score = (int(fixed[x] and only_nonfixed[r]), int(minjump[r]),
                 int(count[r] == 1), -k)
        if best is None or score > best:
            best = score
            example = certificate(x, w, inside, degree, maxima, seeds, marked)

print("TOTALS", dict(sorted(stats.items())))
print("MINIMUM ELIGIBLE POSITIVE JUMP", dict(sorted(jumps.items())))
print("ILLUSTRATIVE SURVIVING WITNESS", example)
print("FIRST COUNTEREXAMPLE", failure)
```
