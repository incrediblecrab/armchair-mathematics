```python
from itertools import permutations, product
from collections import Counter
import numpy as np

def search(n):
    P = np.array(list(permutations(range(1, n + 1))), dtype=np.int8)
    S = np.array(list(product((1, -1), repeat=n)), dtype=np.int8)
    V = (P[:, None, :] * S[None, :, :]).reshape(-1, n)
    powers = 16 ** np.arange(n, dtype=np.int64)
    def key(v):
        return (np.asarray(v, dtype=np.int64) + n) @ powers
    V = V[np.argsort(key(V))]
    keys = key(V)
    def idx(v):
        k = key(v)
        r = np.searchsorted(keys, k)
        assert np.array_equal(keys[r], k)
        return r
    def window(i):
        return tuple(map(int, V[i]))

    N = len(V)
    ids = np.arange(N, dtype=np.int32)
    e = int(idx(tuple(range(1, n + 1))))
    length = np.maximum(-V, 0).sum(axis=1)
    for i in range(n):
        for j in range(i + 1, n):
            length += V[:, i] > V[:, j]

    R = np.empty((n, N), dtype=np.int32)
    for i in range(n):
        U = V.copy()
        if i == 0:
            U[:, 0] *= -1
        else:
            U[:, [i-1, i]] = V[:, [i, i-1]]
        R[i] = idx(U)
    desc = sum((1 << i) * (length[R[i]] < length) for i in range(n))
    assert np.all(np.abs(length[R] - length) == 1)

    labels, columns = [], []
    def add_reflection(name, images):
        labels.append(name)
        columns.append(idx(images[V + n]).astype(np.int32))
    alphabet = np.arange(-n, n + 1, dtype=np.int8)
    for i in range(1, n + 1):
        m = alphabet.copy()
        m[[n+i, n-i]] = [-i, i]
        add_reflection(f"flip({i})", m)
    for i in range(1, n + 1):
        for j in range(i + 1, n + 1):
            for sign in (1, -1):
                m = alphabet.copy()
                m[[n+i, n-i, n+j, n-j]] = [sign*j, -sign*j, sign*i, -sign*i]
                add_reflection(f"swap({i},{sign*j})", m)
    T = np.stack(columns, axis=1)
    assert T.shape == (N, n*n)
    assert np.all(np.diff(np.sort(T, axis=1), axis=1) > 0)
    assert np.array_equal((length[T] < length[:, None]).sum(axis=1), length)

    expanded = np.concatenate((-V[:, ::-1], V), axis=1)
    prefixes = [np.sort(expanded[:, :p], axis=1) for p in range(1, 2*n)]
    def ideal(u):
        z, removal = u, []
        while z != e:
            s = (int(desc[z]) & -int(desc[z])).bit_length() - 1
            assert s >= 0
            removal.append(s)
            z = R[s, z]
        assert len(removal) == length[u]
        I = ids == e
        for s in reversed(removal):
            I |= I[R[s]]
        independent = np.ones(N, dtype=bool)
        for A in prefixes:
            independent &= np.all(A <= A[u], axis=1)
        assert np.array_equal(I, independent)
        return I

    closest = None
    rank_hist = Counter()
    hs = list(range(1, 2*n - 3))
    if n == 5:
        hs.remove(2)
        hs.insert(0, 2)
    for h in hs:
        t = n-h-1 if h <= n-2 else n-h-2
        s = h-n+2 if h <= n-3 else h-n+3
        b = int(idx(tuple(-i for i in range(1, n+1) if i not in (abs(t), n-1)) + (1-n, t)))
        a = int(idx(tuple(-i for i in range(1, n+1) if i not in (abs(s), n)) + (s, n)))
        assert length[b] == (n-1)**2 + h and length[b]-length[a] == 2*h+1
        Ia, Ib = ideal(a), ideal(b)
        X = ids[Ia]
        assert np.all(Ib[X])
        assert np.all(Ib[T[X]].sum(axis=1) == length[b] + 1)
        covers = np.flatnonzero(length[T[b]] == length[b] + 1)
        pos_covers = zero_x = 0
        hist = Counter()
        for col in covers:
            w = int(T[b, col])
            Iw = ideal(w)
            assert np.all(Iw[Ib])
            delta = Iw & ~Ib
            k = delta[T[X]].sum(axis=1)
            ka = int(delta[T[a]].sum())
            degree = Iw[T].sum(axis=1)
            assert np.all(degree[X] == length[w] + k)
            assert degree[Iw].min() == degree[w] == length[w]
            Z = X[k == 0]
            zero_x += len(Z)
            if (n, h) == (5, 2):
                print("starter cover:", window(w), labels[col], "|Iw|", int(Iw.sum()),
                      "k(a)", ka, "k(x) distribution on Ia", dict(sorted(Counter(map(int,k)).items())))
            if not ka:
                continue
            pos_covers += 1
            if not len(Z):
                continue
            Y = T[Z]
            J = (desc[Z] & desc[w])[:, None]
            eligible = Iw[Y] & (length[Y] > length[Z, None]) & ((desc[Y] & J) == J)
            detectors = (eligible & (degree[Y] > length[w])).sum(axis=1)
            hist.update(map(int, detectors))
            counts = eligible.sum(axis=1)
            r = int(np.lexsort((Z, counts, detectors))[0])
            x = int(Z[r])
            score = (int(detectors[r]), int(counts[r]), h)
            if closest is None or score < closest[0]:
                neighbors = [(labels[c], window(T[x,c]), int(length[T[x,c]]), int(degree[T[x,c]]))
                             for c in np.flatnonzero(eligible[r])]
                closest = (score, dict(n=n, h=h, b=window(b), w=window(w), x=window(x),
                                      a=window(a), J=[i for i in range(n) if int(J[r,0]) >> i & 1],
                                      lengths_x_a_b_w=list(map(int, length[[x,a,b,w]])),
                                      degrees_x_a_w=list(map(int, degree[[x,a,w]])),
                                      eligible_neighbors=neighbors))
        rank_hist.update(hist)
        print("n,h", (n,h), "|Ia|,|Ib|", (len(X), int(Ib.sum())),
              "covers, covers with k(a)>0", (len(covers),pos_covers),
              "pairs with k(x)=0 before witness filter", zero_x,
              "filtered histogram (#eligible positive neighbors : #pairs)", dict(sorted(hist.items())),
              flush=True)
    print("RANK", n, "histogram", dict(sorted(rank_hist.items())),
          "minimum example", closest, flush=True)

for n in (5, 6):
    search(n)
```
