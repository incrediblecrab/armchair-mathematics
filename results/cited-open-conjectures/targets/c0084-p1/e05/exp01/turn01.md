```python
from itertools import combinations
from functools import cache
from collections import Counter
import numpy as np

E = tuple(range(1, 8))
A = E + tuple(-v for v in reversed(E))
rank = {v: i for i, v in enumerate(A)}

@cache
def maximum(a, b, c):
    head = tuple(sorted((a, b), key=rank.get, reverse=True))
    used = {abs(a), abs(b), abs(c)}
    return head + (c,) + tuple(-v for v in E if v not in used)

def length(u):
    r = [rank[v] for v in u]
    return sum(v < 0 for v in u) + sum(
        (a > b) + (a > 13-b) for i, a in enumerate(r) for b in r[i+1:]
    )

M = sorted({maximum(a, b, c) for a, b in combinations(A, 2) for c in A
            if len({abs(a), abs(b), abs(c)}) == 3}, key=lambda u: (length(u), u))
idx = {u: i for i, u in enumerate(M)}
L = np.array([length(u) for u in M])
assert len(M) == 840 and (L.min(), L.max()) == (17, 49)

labels = [('F', a, a) for a in E] + [
    (k, a, b) for a, b in combinations(E, 2) for k in ('D', 'P')]
simple = [labels.index(('D', a, a+1)) for a in E[:-1]] + [labels.index(('F', 7, 7))]
def image(label, v):
    k, a, b = label
    if k == 'F':
        return -v if abs(v) == a else v
    if abs(v) not in (a, b):
        return v
    return (1 if v > 0 else -1) * (1 if k == 'D' else -1) * (b if abs(v) == a else a)

maps = [{v: image(t, v) for v in A} for t in labels]
products = [[tuple(f[v] for v in u) for f in maps] for u in M]
assert all(len(set(row)) == 49 for row in products)
raw = sorted(set(M).union(y for row in products for y in row))
ri = {u: i for i, u in enumerate(raw)}
R = np.array([[ri[y] for y in row] for row in products])
RM = np.array([ri[u] for u in M])
P = np.array([idx[maximum(*y[:3])] for y in raw])[R]
actual = R == RM[P]
up = np.array([length(y) for y in raw])[R] > L[:, None]
eligible = actual & up
jump = L[P] - L[:, None]

def desc(u, s):
    return u[6] < 0 if s == 6 else rank[u[s]] > rank[u[s+1]]

def right(u, s):
    v = list(u)
    if s == 6:
        v[6] = -v[6]
    else:
        v[s], v[s+1] = v[s+1], v[s]
    return tuple(v)

@cache
def stripping_word(w):
    u, word = w, []
    while u != E:
        s = next(s for s in range(7) if desc(u, s))
        word.append(s)
        u = right(u, s)
    assert len(word) == length(w)
    return tuple(word)

# All subword products, projected onto right cosets. Read the word
# right-to-left so the next simple reflection acts on the left.
le = np.zeros((840, 840), dtype=bool)
for j, w in enumerate(M):
    inside = le[:, j]
    inside[idx[maximum(*E[:3])]] = True
    for s in stripping_word(w):
        inside[P[inside, simple[s]]] = True

# Independent full-group test: signed permutations embedded in S_14,
# compared componentwise on every sorted prefix, without projection.
def tableau(u):
    p = tuple(rank[v] for v in u + tuple(-v for v in reversed(u)))
    return [v for k in range(1, 14) for v in sorted(p[:k])]
tab = np.array([tableau(u) for u in raw], dtype=np.uint8)

def direct_le(u, w):
    for s in stripping_word(w):
        if desc(u, s):
            u = right(u, s)
    return u == E

stats = {}
jumps, positive_counts, failure_tops = Counter(), Counter(), set()
best = failure = None
for j, w in enumerate(M):
    inside = le[:, j]
    raw_inside = np.all(tab <= tab[RM[j]], axis=1)
    assert np.array_equal(raw_inside[RM], inside)
    assert np.array_equal(raw_inside[R], inside[P])
    d = inside[P].sum(axis=1)
    assert d[j] == L[j] and np.all(d[inside] >= L[j])
    zero = inside & (d == L[j])
    pos = inside & (d > L[j])
    # Compute positivity anywhere before inspecting any neighbor of x.
    need = zero & np.any(le[:, pos], axis=1)
    hits = eligible & pos[P]
    counts = hits.sum(axis=1)
    simple_hit = hits[:, simple].any(axis=1)
    ineligible_hit = (up & ~actual & pos[P]).any(axis=1)
    bad = need & (counts == 0)
    depth = 49 - int(L[j])
    bucket = 'depth 0-1' if depth < 2 else 'depth 2-6' if depth <= 6 else 'depth 7-32'
    row = Counter(tops=1, comparable=int(inside.sum()), zero=int(zero.sum()),
                  need=int(need.sum()), failures=int(bad.sum()),
                  unique=int((need & (counts == 1)).sum()),
                  no_simple=int((need & ~simple_hit).sum()),
                  has_ineligible_positive=int((need & ineligible_hit).sum()))
    for key in ('all', bucket):
        stats.setdefault(key, Counter()).update(row)
    for i in np.flatnonzero(need):
        z = int(np.flatnonzero(le[i] & pos)[0])
        n = int(counts[i])
        positive_counts[n] += 1
        if n == 0:
            failure_tops.add(j)
            if failure is None:
                failure = (int(i), j, z)
        else:
            h = int(jump[i, hits[i]].min())
            jumps[h] += 1
            key = (depth >= 7, h, not simple_hit[i], n == 1,
                   -int((eligible[i] & inside[P[i]]).sum()), depth)
            if best is None or key > best[0]:
                best = (key, (int(i), j, z))

for k, v in stats.items():
    print(k, dict(v))
print("minimum eligible positive length jump:", dict(sorted(jumps.items())))
print("number of eligible positive neighbors:", dict(sorted(positive_counts.items())))
print("distinct failing tops:", len(failure_tops))

case = failure if failure is not None else (best[1] if best is not None else None)
if case is not None:
    i, j, k = case
    x, w, z = M[i], M[j], M[k]
    @cache
    def direct_degree(u):
        return sum(direct_le(tuple(f[v] for v in u), w) for f in maps)
    assert direct_le(x, z) and direct_le(z, w)
    assert direct_degree(x) == length(w) < direct_degree(z)
    print("COUNTEREXAMPLE" if failure is not None else "non-failure witness example")
    print("x, w, z:", x, w, z)
    print("lengths x,w,z:", length(x), length(w), length(z))
    print("degrees x,z:", direct_degree(x), direct_degree(z))
    endpoints = []
    for t, y in zip(labels, products[i]):
        if all(desc(y, s) for s in (0, 3, 4, 5, 6)) and direct_le(x, y) and direct_le(y, w):
            endpoints.append((t, y, length(y)-length(x), direct_degree(y)))
    assert len(endpoints) == int((eligible[i] & le[P[i], j]).sum())
    assert (not any(d > length(w) for _, _, _, d in endpoints)) == (failure is not None)
    print("all eligible endpoints (left label, window, length jump, degree):")
    for e in endpoints:
        print(e)
```
