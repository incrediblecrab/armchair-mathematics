```python
import itertools
from collections import Counter
import numpy as np

# Paper numbering: 1-2-3-4-5, with 6 attached to 3.
G = ((1,), (0, 2), (1, 3, 5), (2, 4), (3,), (2,))
c, A = 2, (1, 3, 5)
S = tuple(range(6))
rho = (1,) * 6
orbit, index = [rho], {rho: 0}
parent, first, length, support, ordered = [-1], [-1], [0], [0], [0]
left = []
for b, p in enumerate(orbit):
    row = []
    for i in S:
        v = list(p)
        v[i] = -p[i]
        for j in G[i]:
            v[j] += p[i]
        v = tuple(v)
        k = index.get(v)
        if k is None:
            k = index[v] = len(orbit)
            orbit.append(v)
            parent.append(b)
            first.append(i)
            length.append(length[b] + 1)
            support.append(support[b] | (1 << i))
            ordered.append(ordered[b] | (support[b] if i == c else 0))
        row.append(k)
    left.append(row)

N = len(orbit)
L = np.asarray(left, dtype=np.int32)
ell = np.asarray(length, dtype=np.int16)
support, ordered = np.asarray(support), np.asarray(ordered)
pidx, gen = np.asarray(parent), np.asarray(first)
layers = [np.flatnonzero(ell == h) for h in range(int(ell.max()) + 1)]
assert (N, int(ell.max()), len(layers[-1])) == (51840, 36, 1)
ids = np.arange(N, dtype=np.int32)
R = np.empty_like(L)
R[0] = L[0]
for v in layers[1:]:
    R[v] = L[R[pidx[v]], gen[v, None]]

def word(k):
    out = []
    while k:
        out.append(first[k])
        k = parent[k]
    return out

def element(seq):
    k = 0
    for i in seq:
        k = R[k, i]
    return k

def show(k):
    return ''.join(str(i + 1) for i in word(k)) or 'e'

def embedding(v, b):
    seq = word(b)
    pos = []
    for j in reversed(range(len(seq))):
        k = R[v, seq[j]]
        if ell[k] < ell[v]:
            v = k
            pos.append(j + 1)
    assert v == 0
    return pos[::-1]

w0 = layers[-1].item()
rev = ids.copy()  # b -> w0 b
for i in reversed(word(w0)):
    rev = L[rev, i]
assert np.array_equal(rev[rev], ids) and np.all(ell[rev] + ell == 36)

unit = [tuple(int(i == j) for j in S) for i in S]
actions = {unit[i]: L[:, i] for i in S}
roots = list(actions)
for a in roots:
    for i in S:
        v = list(a)
        v[i] = sum(a[j] for j in G[i]) - a[i]
        if min(v) < 0:
            v = [-x for x in v]
        v = tuple(v)
        if v not in actions:
            actions[v] = L[actions[a][L[:, i]], i]
            roots.append(v)
roots.sort(key=lambda a: (sum(a), a))
assert len(roots) == 36
nb = np.column_stack([actions[a] for a in roots])  # nb[b,t] = t b
assert np.all(np.diff(np.sort(nb, axis=1), axis=1) > 0)
diff = ell[:, None] - ell[nb]
down, cover = diff > 0, diff == 1
assert np.array_equal(down.sum(axis=1), ell)
asc = ell[R] > ell[:, None]

def rootname(t):
    return ''.join(map(str, roots[t]))

def mask(B):
    return sum(1 << i for i in B)

def hist(values):
    return dict(sorted(Counter(map(int, values)).items()))

def F(k, B):
    return {i + 1: [rootname(t) for t in range(36)
                    if not (ordered[nb[k, t]] & (1 << i))] for i in B}

def propagate(seed):
    # Largest BFS index of a seed below b, or -1. No parabolic filter here.
    hit = np.where(seed, ids, -1)
    for v in layers[1:]:
        inherited = np.where(cover[v], hit[nb[v]], -1).max(axis=1)
        hit[v] = np.maximum(hit[v], inherited)
    return hit

for B in [*itertools.combinations(A, 2), A]:
    m = mask(B)
    J = tuple(i for i in S if i not in B)
    u = element((c,) + B)
    w = rev[u]
    inside = (ordered & m) == m
    minimal = asc[:, J].all(axis=1)
    starts = inside & minimal
    assert starts[u] and ell[w] == 35 - len(B)
    missing = m & ~ordered[nb]
    q = 1 + len(B) - np.count_nonzero(missing, axis=1)

    # Independent check: build [e,w] directly by subword products and
    # count all 36 left reflections there in the original coordinates.
    native = np.zeros(N, dtype=bool)
    native[0] = True
    for i in word(w):
        native[R[np.flatnonzero(native), i]] = True
    degree = native[nb].sum(axis=1)
    assert np.array_equal(native[rev], inside)
    assert np.array_equal(degree[rev] - ell[w], q)
    assert np.all(q[inside] >= 0)
    assert np.array_equal(minimal, (~asc[rev][:, J]).all(axis=1))

    witness = propagate(inside & (q > 0))
    zero = starts & (q == 0)
    decisive = zero & (witness >= 0)
    eligible = down & starts[nb]
    detects = eligible & (q[nb] > 0)
    nd = detects.sum(axis=1)
    nc = (detects & cover).sum(axis=1)
    bad = decisive & (nd == 0)
    assert not np.any((nd > 0) & zero & ~decisive)

    # Exact embedded A3/D4 subtest; compare intrinsic and ambient defects.
    K = (c,) + B
    sub = (support & ~mask(K)) == 0
    cols = [t for t, a in enumerate(roots) if all(not a[j] for j in S if j not in K)]
    assert (int(sub.sum()), len(cols)) == ((192, 12) if len(B) == 3 else (24, 6))
    v = np.flatnonzero(sub & inside)
    local_nb = nb[np.ix_(v, cols)]
    assert np.all(sub[local_nb])
    assert np.array_equal(inside[local_nb].sum(axis=1) - (len(cols) - ell[u]), q[v])

    print("B", tuple(i+1 for i in B), "length(w)", int(ell[w]), "|I_w|", int(inside.sum()))
    for name, scope in [('embedded', sub), ('E6', np.ones(N, dtype=bool))]:
        d = scope & decisive
        print(name, "starts/zero/decisive/failures",
              [int((scope & s).sum()) for s in (starts, zero, decisive, bad)],
              "detector-count histogram", hist(nd[d]),
              "decisive without detecting cover", int((d & (nc == 0)).sum()))
    common = (missing == m).sum(axis=1)
    print("common-intersection size histograms: zero / positive / decisive",
          *[hist(common[s]) for s in (zero, starts & (q > 0), decisive)])

    if bad.any() or (B == A and decisive.any()):
        pool = np.flatnonzero(bad if bad.any() else decisive)
        forbidden = (down & inside[nb] & ~minimal[nb] & (q[nb] > 0)).sum(axis=1)
        b = min(pool, key=lambda k: (nd[k], -int(common[k] > 0), -forbidden[k], ell[k], k))
        choices = nb[b, detects[b]]
        a = (min(choices, key=lambda k: (-int(common[k]), ell[b]-ell[k], k))
             if len(choices) else witness[b])
        x, z = rev[b], rev[a]
        print("EXAMPLE", "FAILURE" if bad[b] else "detected",
              "u,b,a =", show(u), show(b), show(a), "w,x,z =", show(w), show(x), show(z))
        print("positions (1-based): u in a, a in b =", embedding(u, a), embedding(a, b))
        print("d_w(x), d_w(z) =", int(degree[x]), int(degree[z]), "F(b), F(a) =", F(b,B), F(a,B))
        if B == A:
            print("two-leaf control defects at the SAME x,z (no parabolic filter):",
                  [(tuple(i+1 for i in C), *[3 - int(np.count_nonzero(missing[k] & mask(C)))
                                             for k in (b,a)]) for C in itertools.combinations(A,2)])
        print("ALL eligible upward neighbors: (original left root, reversed word rb, length rise, d_w)")
        for t in np.flatnonzero(eligible[b]):
            v = nb[b,t]
            y = rev[v]
            orig = np.flatnonzero(nb[x] == y).item()
            print(rootname(orig), show(v), int(ell[y]-ell[x]), int(degree[y]))
    elif B == A:
        for label, s in [('zero', zero), ('positive', starts & (q > 0))]:
            pool = np.flatnonzero(s)
            if len(pool):
                b = min(pool, key=lambda k: (-int(common[k]), ell[k], k))
                print("overlap example", label, "b =", show(b), "d_w(w0 b) =", int(degree[rev[b]]),
                      "F(b) =", F(b,B))
```
