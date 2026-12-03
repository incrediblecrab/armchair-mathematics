```python
import numpy as np

def locate(keys, values):
    ix = np.searchsorted(keys, values)
    assert np.array_equal(keys[ix], values)
    return ix

def orbit(A, dom, stride, generators):
    # Keys encode lambda - b lambda in the simple-root basis.
    cur = np.array([0], dtype=np.int64)
    levels = []
    while cur.size:
        levels.append(cur)
        D = ((cur[:, None] // stride) % 128).astype(np.int16)
        Z = dom - D @ A
        nxt = []
        for s in generators:
            m = Z[:, s] > 0
            if np.any(m):
                assert np.all(D[m, s] + Z[m, s] < 128)
                nxt.append(cur[m] + stride[s] * Z[m, s].astype(np.int64))
        cur = np.unique(np.concatenate(nxt)) if nxt else np.empty(0, np.int64)
    keys = np.concatenate(levels)
    L = np.repeat(np.arange(len(levels), dtype=np.int16), list(map(len, levels)))
    order = np.argsort(keys)
    keys, L = keys[order], L[order]
    assert np.all(keys[1:] > keys[:-1])
    D = ((keys[:, None] // stride) % 128).astype(np.int16)
    return keys, L, D, dom - D @ A

def root_system(A):
    roots = list(map(tuple, np.eye(len(A), dtype=np.int16).tolist()))
    seen = set(roots)
    for r in roots:
        for s in np.flatnonzero(np.array(r) @ A < 0):
            u = list(r)
            u[s] -= int(np.array(r) @ A[:, s])
            u = tuple(u)
            if u not in seen:
                roots.append(u)
                seen.add(u)
    return np.array(roots, dtype=np.int16)

def representative(z, A):
    # Return the minimal representative as a product-order word and its root matrix.
    v = z.copy()
    B = np.eye(len(A), dtype=np.int16)
    word = []
    while np.any(v < 0):
        s = int(np.flatnonzero(v < 0)[0])
        word.append(s + 1)
        B -= B[:, s, None] * A[s]
        v -= v[s] * A[s]
    return ''.join(map(str, word)) or 'e', B

def regular_E6(A, R, stride):
    # The orbit of regular rho is the full group. A left-descent tree gives
    # a reduced word at each element, independently of any parabolic face.
    n = len(A)
    keys, L, _, Z = orbit(A, np.ones(n, np.int16), stride, range(n))
    assert len(keys) == 51840 and max(L) == 36
    lead = np.argmax(Z < 0, axis=1)
    pk = keys + Z[np.arange(len(keys)), lead] * stride[lead]
    pk[0] = 0
    parent = locate(keys, pk)
    layers = [np.flatnonzero(L == d) for d in range(1, 37)]
    support = np.zeros(len(keys), dtype=np.int16)
    for ix in layers:
        p = parent[ix]
        assert np.all(L[p] + 1 == L[ix])
        support[ix] = support[p] | (1 << lead[ix])
    T = locate(keys, keys[:, None] + (Z @ R.T) * (R @ stride)).astype(np.int32)
    return L, lead, parent, layers, support, T

def project_regular(reg, A, dom, keys, L, stride):
    gl, lead, parent, layers, _, _ = reg
    D = np.zeros((len(gl), len(A)), dtype=np.int16)
    for ix in layers:
        p, s = parent[ix], lead[ix]
        D[ix] = D[p]
        D[ix, s] += dom[s] - np.sum(D[p] * A[s], axis=1)
    pi = locate(keys, D @ stride)
    minimal = gl == L[pi]
    m = np.flatnonzero(minimal)
    assert np.array_equal(np.sort(pi[m]), np.arange(len(keys)))
    lift = np.empty(len(keys), np.int32)
    lift[pi[m]] = m
    return pi, minimal, lift

def direct_check(reg, proj, i, j, q, ellw):
    gl, lead, parent, layers, support, T = reg
    pi, _, _ = proj
    above = np.zeros(len(gl), dtype=bool)
    # Subword criterion: i occurs before j in the fixed reduced word.
    for ix in layers:
        p = parent[ix]
        above[ix] = above[p] | ((lead[ix] == i) & ((support[p] & (1 << j)) != 0))
    assert np.array_equal(above, q[pi] >= 0)
    degree = np.count_nonzero(above[T], axis=1)
    assert np.array_equal(degree[above], ellw + q[pi[above]])
    return above

def search(n):
    S = range(n)
    edges = [(s, s + 1) for s in range(n - 2)] + [(2, n - 1)]
    A = 2 * np.eye(n, dtype=np.int16)
    for i, j in edges:
        A[i, j] = A[j, i] = -1
    stride = np.left_shift(np.int64(1), 7 * np.arange(n, dtype=np.int64))
    R = root_system(A)
    nr = len(R)
    assert nr == {6: 36, 7: 63, 8: 120}[n]
    rc, RA, height = R @ stride, R @ A, R.sum(axis=1)
    reg = regular_E6(A, R, stride) if n == 6 else None
    expected = {
        6: [27, 216, 720, 216, 27, 72],
        7: [126, 2016, 10080, 4032, 756, 56, 576],
        8: [2160, 69120, 483840, 241920, 60480, 6720, 240, 17280],
    }[n]
    totals = np.zeros(9, np.int64)
    best = None
    first_failure = None
    direct_inside = 0
    for j in S:
        K = [s for s in S if s != j]
        dom = np.eye(n, dtype=np.int16)[j]
        keys, L, D, Z = orbit(A, dom, stride, S)
        assert len(keys) == expected[j]
        proj = project_regular(reg, A, dom, keys, L, stride) if reg else None
        for i in np.flatnonzero(A[j] == -1):
            facekeys = orbit(A, dom, stride, [s for s in S if s != i])[0]
            face = D[:, i] == 0
            assert np.array_equal(keys[face], facekeys)
            # Reverse every reflection from F, counting labels, not just
            # distinct target cosets. This counts all misses of the full I_w.
            targets = facekeys[:, None] + (Z[face] @ R.T) * rc
            hits = np.zeros(len(keys), np.int16)
            np.add.at(hits, locate(keys, targets).ravel(), 1)
            q = 2 - hits
            q[face] = -1
            assert np.all(q[~face] >= 0) and L[~face].min() == 2
            above = direct_check(reg, proj, i, j, q, nr - 2) if reg else None
            if reg:
                direct_inside += int(above.sum())
            witness = np.where(q > 0, np.arange(len(q)), -1)
            zeros = np.flatnonzero(q == 0)
            row = [1, int((~face).sum()), len(zeros), 0, 0, 0, 0, 0, 0]
            for b in zeros[np.argsort(L[zeros], kind='stable')]:
                word, B = representative(Z[b], A)
                assert len(word) == L[b]
                g = R @ Z[b]
                to = locate(keys, keys[b] + g * rc)
                # t b is minimal iff t b(alpha_k) is positive for every k in K.
                # Roots have one sign, so their heights suffice to test this.
                h = B.sum(axis=0)[None, :] - height[:, None] * (RA @ B)
                minimal = np.all(h[:, K] > 0, axis=1)
                down = g < 0
                assert np.all(L[to[down]] < L[b])
                eligible = down & minimal & (q[to] >= 0)
                if reg:
                    pi, ismin, lift = proj
                    full = reg[-1][lift[b]]
                    exact = above[full] & ismin[full] & (reg[0][full] < L[b])
                    assert np.array_equal(exact, eligible)
                cover = eligible & (L[to] == L[b] - 1)
                wc = to[cover & (witness[to] >= 0)]
                positive = eligible & (q[to] > 0)
                nd = int(positive.sum())
                if not len(wc):
                    assert nd == 0
                    continue
                witness[b] = witness[wc[0]]
                row[3] += 1
                row[4] += nd == 1
                row[5] += not np.any(positive & cover)
                row[6] += not np.any(positive & (height == 1))
                hidden = int(np.sum(down & ~minimal & (q[to] > 0)))
                row[7] += hidden > 0
                row[8] += nd == 0
                score = (nd != 0, nd, int(np.any(positive & (height == 1))),
                         int(eligible.sum()), -hidden, len(word))
                if (best is None or score < best[0]) or (not nd and first_failure is None):
                    def details(u):
                        gs = R @ Z[u]
                        ends = locate(keys, keys[u] + gs * rc)
                        misses = [tuple(map(int, a)) for a in R[face[ends]]]
                        assert len(misses) == 2 - q[u]
                        return (representative(Z[u], A)[0], int(nr - 2 + q[u]), misses)
                    record = dict(i=int(i+1), j=j+1, ellw=nr-2,
                                  b=details(b), witness=details(witness[b]),
                                  eligible=[(tuple(map(int, R[r])), details(to[r]))
                                            for r in np.flatnonzero(eligible)],
                                  hidden_positive=hidden)
                    if best is None or score < best[0]:
                        best = score, record
                    if not nd and first_failure is None:
                        first_failure = record
                        print("COUNTEREXAMPLE", n, record, flush=True)
            totals += row
            print("edge", n, int(i+1), j+1, row, flush=True)
    print("TOTAL E"+str(n), totals.tolist(), flush=True)
    if reg:
        print("E6 full-group subword membership comparisons:", 10*51840,
              "direct in-interval degree comparisons:", direct_inside, flush=True)
    if best:
        print("E"+str(n), "example (words after w0; roots label moves on b side):",
              best[1], flush=True)

print("columns: tops, comparable maximal starts, zero starts, decisive, unique detector,"
      " no cover detector, no simple detector, some hidden detector, failures", flush=True)
for rank in (6, 7, 8):
    search(rank)
```
