```python
from itertools import permutations, product, combinations
import numpy as np

# Window (v(1),...,v(5)); s0 changes the first sign, si swaps positions i,i+1.
W = [tuple(a*b for a, b in zip(p, signs))
     for p in permutations(range(1, 6)) for signs in product((1, -1), repeat=5)]
idx = {v: i for i, v in enumerate(W)}
N = len(W)
assert len(idx) == N == 3840
pairs = list(combinations(range(5), 2))
ops = [(i, i, -1) for i in range(5)] + [(i, j, s) for s in (1, -1) for i, j in pairs]

def right(v, op):
    i, j, s = op
    u = list(v)
    u[i], u[j] = s*v[j], s*v[i]
    return tuple(u)

R = np.array([[idx[right(v, o)] for o in ops] for v in W], dtype=np.intp)
L = np.array([sum(a < 0 for a in v) +
              sum(int(v[i] > v[j]) + int(v[i]+v[j] < 0) for i, j in pairs)
              for v in W], dtype=np.int16)
simple = R[:, [0] + [ops.index((i, i+1, 1)) for i in range(4)]]
D = ((L[simple] < L[:, None]) * (1 << np.arange(5))).sum(axis=1)
assert np.all(np.diff(np.sort(R, axis=1), axis=1) > 0)
assert np.array_equal((L[R] < L[:, None]).sum(axis=1), L)
assert np.all(np.abs(L[simple] - L[:, None]) == 1)

# Subword recursion: if w=u*s is reduced, I_w = I_u union (I_u*s).
I = np.zeros((N, N), dtype=bool)
order = np.argsort(L, kind="stable")
for w in order:
    if L[w] == 0:
        I[w, w] = True
    else:
        s = int(np.flatnonzero(L[simple[w]] < L[w])[0])
        u = simple[w, s]
        I[w] = I[u] | I[u, simple[:, s]]

# Independent Bruhat test on the alphabet -5,...,-1,1,...,5.
expanded = np.array([tuple(-a for a in reversed(v)) + v for v in W], dtype=np.int8)
prefix = np.concatenate([np.sort(expanded[:, :k], axis=1) for k in range(1, 10)], axis=1)
pop = np.array([m.bit_count() for m in range(32)])
subsets = sorted(range(1, 32), key=lambda m: (m.bit_count(), m))
stats = np.zeros((6, 4), dtype=np.int64)
hits_by_min_size = [0]*6
best = None
regular_tops = 0

for w in order:
    b, lw = I[w], int(L[w])
    assert np.array_equal(b, (prefix <= prefix[w]).all(axis=1))
    deg = b[R].sum(axis=1, dtype=np.int16)
    q = deg[b] - lw
    assert np.all(q >= 0) and q.sum() == (2*L[b] - lw).sum()
    pos = b & (deg > lw)
    regular_tops += int(not pos.any())
    X = np.flatnonzero(b & (deg == lw))
    n = R[X]
    P = pos[n] & (L[n] > L[X, None])
    hasP = P.any(axis=1)
    # Directly check for a positive vertex anywhere above x, even if not adjacent.
    assert np.array_equal(hasP, I[pos].any(axis=0)[X])
    K = D[X] & D[w]
    eligible = (D[n] & K[:, None]) == K[:, None]
    some_hidden = (P & ~eligible).any(axis=1)
    hit = hasP & ~(P & eligible).any(axis=1)
    for col, mask in enumerate((np.ones(len(X), dtype=bool), hasP, some_hidden, hit)):
        stats[:, col] += np.bincount(pop[K[mask]], minlength=6)
    for i in np.flatnonzero(hit):
        x, k = int(X[i]), int(K[i])
        lost = [k & ~int(D[y]) for y in n[i, P[i]]]
        j = next(m for m in subsets if (m & k) == m and all(m & a for a in lost))
        h = j.bit_count()
        hits_by_min_size[h] += 1
        score = (h != 2, lw, int(L[x]), len(lost), W[x], W[w])
        if best is None or score < best[0]:
            best = (score, x, int(w), k, j)

print("tops, comparable pairs, everywhere-zero tops:", N, int(I.sum()), regular_tops)
print("rows |K|=0..5; columns: zero-defect x, nonempty P, some P hidden by K, all nonempty P hidden by K")
print(stats)
print("hits by minimum number of generators needed, sizes 0..5:", hits_by_min_size)
print("All subword/rank, defect-sum, and positive-above/positive-neighbor checks passed.")

if best is not None:
    _, x, w, k, j = best
    def bits(m):
        return [s for s in range(5) if int(m) & (1 << s)]
    def left(v, op):
        i, b, s = op
        a, b = i+1, b+1
        def image(z):
            t = abs(z)
            u = s*b if t == a else s*a if t == b else t
            return u if z > 0 else -u
        return tuple(map(image, v))
    def row(v):
        a = np.array([idx[left(W[v], o)] for o in ops])
        assert set(a) == set(R[v])
        ok = (prefix[a] <= prefix[w]).all(axis=1)
        return a, ok, sum(1 << int(t) for t in np.flatnonzero(ok))

    print("x, w, length(w), K, minimum hiding J:", W[x], W[w], int(L[w]), bits(k), bits(j))
    print("left reflection mask bit order (1-based absolute values; sign -1 negates after swap):",
          [(a+1, b+1, s) for a, b, s in ops])
    a, ok, mask = row(x)
    print("x: length, descents, degree, accepted-left-reflection mask:",
          int(L[x]), bits(D[x]), mask.bit_count(), hex(mask))
    print("ALL upward neighbors <=w: left bit, window, length, descents, degree, lost from K, in M_J, in M_K, degree mask")
    for t in np.flatnonzero(ok & (L[a] > L[x])):
        y = a[t]
        _, _, m = row(y)
        print(int(t), W[y], int(L[y]), bits(D[y]), m.bit_count(), bits(k & ~int(D[y])),
              (int(D[y]) & j) == j, (int(D[y]) & k) == k, hex(m))
```
