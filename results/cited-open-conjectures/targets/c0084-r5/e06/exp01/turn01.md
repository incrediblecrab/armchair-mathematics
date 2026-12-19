```python
import numpy as np
from collections import Counter

# Bourbaki numbering: 1-3-4-5-6-7-8, with 2 attached to 4.
A = 2 * np.eye(8, dtype=np.int64)
for i, j in [(1,3), (3,4), (2,4), (4,5), (5,6), (6,7), (7,8)]:
    A[i-1, j-1] = A[j-1, i-1] = -1
rho = np.ones(8, dtype=np.int64)
omega = np.eye(8, dtype=np.int64)[0]
def key(v):
    return tuple(v.tolist())
def step(v, i):
    return v - v[i] * A[i]

# Positive roots in simple-root coordinates; weights use Dynkin labels.
roots = list(np.eye(8, dtype=np.int64))
seen = set(map(key, roots))
for a in roots:
    for i, k in enumerate(A @ a):
        if k < 0:
            b = a.copy()
            b[i] -= k
            if key(b) not in seen:
                seen.add(key(b))
                roots.append(b)
R = np.array(sorted(roots, key=lambda a: (int(sum(a)), key(a))))
RA = R @ A
assert len(R) == 120
def products(v):
    return v - (R @ v)[:, None] * RA

# Store L(C)rho separately from C's orbit weight: rho is regular,
# so equality on rho tests equality of actual Weyl group elements.
v = rho.copy()
suffix = ""
while any(v[1:] > 0):
    i = next(i for i in range(1, 8) if v[i] > 0)
    v = step(v, i)
    suffix = str(i+1) + suffix
assert len(suffix) == 42
weights, regular = [omega], [v]
ids = {key(omega): 0}
prefix, rank, parent, simple = [""], [0], [None], []
for c, v in enumerate(weights):
    row = []
    for i in range(8):
        y = step(v, i)
        k = key(y)
        if k not in ids:
            assert v[i] > 0 and regular[c][i] > 0
            ids[k] = len(weights)
            weights.append(y)
            regular.append(step(regular[c], i))
            prefix.append(str(i+1) + prefix[c])
            rank.append(rank[c] + 1)
            parent.append((c, i))
        row.append(ids[k])
    simple.append(row)
n = len(weights)
assert n == 2160 and max(rank) == 78
regular = np.array(regular)
assert np.all(np.sum(regular @ R.T < 0, axis=1) == np.array(rank) + 42)
one = [1 << i for i in range(n)]
def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

N, eligible, upward, down, dest = [], [], [], [], []
for c, v in enumerate(weights):
    dst = [ids[key(y)] for y in products(v)]
    dest.append(dst)
    different = set(dst) - {c}
    assert dst.count(c) == 42 and len(different) == 78
    N.append(sum(one[b] for b in different))
    asc = R @ regular[c] > 0
    ismax = np.all(products(regular[c]) == regular[dst], axis=1)
    assert all(bool(a) == (rank[b] > rank[c]) for a, b in zip(asc, dst))
    upward.append(sum(one[dst[t]] for t in np.flatnonzero(asc)))
    eligible.append(sum(one[dst[t]] for t in np.flatnonzero(asc & ismax)))

    # Quotient covers have rank difference one and a reflection label.
    D = one[c]
    for b in different:
        if rank[b] == rank[c] - 1:
            D |= down[b]
    # Independent subword check along a reduced word for the minimum.
    if parent[c] is not None:
        p, i = parent[c]
        D2 = down[p]
        for b in members(down[p]):
            D2 |= one[simple[b][i]]
        assert D == D2
    down.append(D)
assert down[-1].bit_count() == n

stats, hist, by_colength = {}, {}, Counter()
best = None
best_key = None
for u, D in enumerate(down):
    k = 78 - rank[u]
    group = "colength 0-1" if k < 2 else "colength 2-8" if k <= 8 else "colength 9-78"
    s = stats.setdefault(group, Counter())
    h = hist.setdefault(group, Counter())
    s["tops"] += 1
    s["comparable"] += D.bit_count()
    pos = closure = 0
    for c in members(D):
        q = (N[c] & D).bit_count() - rank[u]
        assert q >= 0
        if q:
            pos |= one[c]
            closure |= down[c]
    assert not pos & one[u]
    s["zero"] += D.bit_count() - pos.bit_count()
    decisive = closure & ~pos
    assert not decisive & ~D
    s["decisive"] += decisive.bit_count()
    s["decisive_tops"] += bool(decisive)
    if decisive:
        by_colength[k] += decisive.bit_count()
    for c in members(decisive):
        survivors = eligible[c] & pos
        m = survivors.bit_count()
        rejected = (upward[c] & pos & ~eligible[c]).bit_count()
        h[m] += 1
        # Prefer an actual counterexample; otherwise a new one-survivor
        # case with as many rejected positive products as possible.
        priority = (m != 0, k < 9, m, -rejected, rank[u], rank[c], c)
        if best_key is None or priority < best_key:
            z = (next(members(survivors)) if survivors else
                 next(z for z in members(pos) if down[z] & one[c]))
            best_key = priority
            best = (c, u, z, m, rejected)
for group in sorted(stats):
    print(group, dict(stats[group]), "positive eligible counts:", dict(sorted(hist[group].items())))
print("decisive pairs by top colength:", sorted(by_colength.items()))
print("counterexamples:", sum(h[0] for h in hist.values()))

# Independent full-W certificate for the selected pair. To test g <= w,
# scan a reduced word for w from the left, taking a left descent of g
# whenever available (Bruhat lifting); accept exactly when g reaches e.
def le(V, word):
    X = np.array(V, dtype=np.int64, ndmin=2, copy=True)
    for ch in word:
        i = int(ch)-1
        X -= np.minimum(X[:, i], 0)[:, None] * A[i]
    return np.all(X == rho, axis=1)

if best is not None:
    c, u, z, m, rejected = best
    word = prefix[u] + suffix
    def direct_degree(g):
        return int(le(products(g), word).sum())
    assert le(regular[c], prefix[z] + suffix)[0] and le(regular[z], word)[0]
    print("Selected", "COUNTEREXAMPLE" if m == 0 else "near miss",
          "at colength", 78-rank[u])
    print("Reduced words: append common suffix", suffix, "to each prefix.")
    for label, b in [("base", c), ("top", u), ("witness", z)]:
        degree = direct_degree(regular[b])
        assert degree == 42 + (N[b] & down[u]).bit_count()
        print(label, "prefix", repr(prefix[b]), "length", 42+rank[b], "degree", degree)
    X = products(regular[c])
    below = le(X, word)
    assert int(below.sum()) == len(word)
    allowed = []
    bad_positive = 0
    for t in np.flatnonzero(below & (R @ regular[c] > 0)):
        b = dest[c][t]
        d = direct_degree(X[t])
        assert d == 42 + (N[b] & down[u]).bit_count()
        if np.array_equal(X[t], regular[b]):
            allowed.append(("".join(map(str, R[t].tolist())), d))
        elif d > len(word):
            bad_positive += 1
    assert sum(d > len(word) for _, d in allowed) == m and bad_positive == rejected
    print("All eligible upward neighbors below top (left root coefficients, direct degree):", allowed)
    print("Positive upward products failing maximality:", bad_positive)
```
