```python
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix

@lru_cache(None)
def bases(n, r, q):
    blocks = []
    for piv in combinations(range(n), r):
        free = [(i, j) for i, p in enumerate(piv)
                for j in range(p + 1, n) if j not in piv]
        a = np.zeros((q**len(free), r, n), dtype=np.int16)
        a[:, range(r), piv] = 1
        t = np.arange(len(a), dtype=np.int32)
        for i, j in free:
            a[:, i, j] = t % q
            t //= q
        blocks.append(a)
    return np.concatenate(blocks)

def point_lookup(n, q):
    p = bases(n, 1, q)[:, 0, :]
    w = q**np.arange(n, dtype=np.int32)
    lut = np.full(q**n, -1, dtype=np.int32)
    for t in range(1, q):
        lut[((t*p) % q) @ w] = np.arange(len(p))
    def ids(a):
        return lut[(np.asarray(a, dtype=np.int32) % q) @ w]
    return ids

def run(q):
    ids = point_lookup(5, q)
    W = {r: bases(5, r, q) for r in range(1, 5)}
    N = [1] + [len(W[r]) for r in range(1, 5)] + [1]
    incid = {}
    def store(i, j, rows):
        rows = np.asarray(rows, dtype=np.int32)
        assert rows.shape[0] == N[j] and rows.min() >= 0 and rows.max() < N[i]
        assert np.all(np.diff(np.sort(rows, axis=1), axis=1) > 0)
        ptr = np.arange(N[j]+1, dtype=np.int32)*rows.shape[1]
        incid[i, j] = csr_matrix((np.ones(rows.size, dtype=np.int64),
                                  rows.ravel(), ptr), shape=(N[j], N[i]))

    pts = {}
    for j in range(2, 5):
        local = bases(j, 1, q)[:, 0, :]
        pts[j] = ids(local @ W[j])
        store(1, j, pts[j])

    line = np.full((N[1], N[1]), -1, dtype=np.int32)
    for a, b in combinations(range(q+1), 2):
        u, v = pts[2][:, a], pts[2][:, b]
        line[u, v] = line[v, u] = np.arange(N[2])
    for j in (3, 4):
        pair = point_lookup(j, q)(bases(j, 2, q))
        store(2, j, line[pts[j][:, pair[:, 0]], pts[j][:, pair[:, 1]]])
    plane_basis = ids(W[3])
    in_hyp = np.zeros((N[4], N[1]), dtype=bool)
    in_hyp[np.arange(N[4])[:, None], pts[4]] = True
    store(3, 4, np.stack([np.flatnonzero(h[plane_basis[:, 0]] &
                                          h[plane_basis[:, 1]] &
                                          h[plane_basis[:, 2]]) for h in in_hyp]))

    e0 = ids([1, 0, 0, 0, 0])
    slices = [ids([[(-u*v-w*w) % q, 1, u, v, w]
                   for v, w in product(range(q), repeat=2)]) for u in range(q)]
    dirs = [(1, (-a*a) % q, a) for a in range(q)] + [(0, 1, 0)]
    pencils = [ids([[b, 0, *d] for b in range(q)]) for d in dirs]
    assert len(set([int(e0), *np.concatenate(slices), *np.concatenate(pencils)])) == (q+1)*(q*q+1)

    def surviving(sm, dm, extra):
        k = [np.ones(1, dtype=np.int64), np.zeros(N[1], dtype=np.int64)]
        k[1][e0] = 1
        for i in range(q):
            if sm >> i & 1:
                k[1][slices[i]] = 1
            if dm >> i & 1:
                k[1][pencils[i]] = 1
        if extra:
            k[1][pencils[q]] = 1
        # A point set spans W iff it spans two different hyperplanes of W.
        for j in range(2, 5):
            k.append((incid[j-1, j] @ k[j-1] >= 2).astype(np.int64))
        k.append(np.array([int(k[4].sum() >= 2)], dtype=np.int64))
        return k

    def flags(k):
        f, ends = [1], {}
        for m in range(1, 16):
            j = m.bit_length()
            t = m ^ (1 << (j-1))
            ends[m] = k[j] if not t else k[j]*(incid[t.bit_length(), j] @ ends[t])
            f.append(int(ends[m].sum()))
        beta = f.copy()
        for bit in (1, 2, 4, 8):
            for m in range(16):
                if m & bit:
                    beta[m] -= beta[m ^ bit]
        return tuple(f), (beta[15], beta[14]+beta[13]+beta[11], beta[10])

    def kernel_value(k, x):
        # m[i,j](Y) = sum_{X of rank i} H*(0,X)(x) mu(X,Y).
        def push(i, j, v):
            if i == 0:
                return np.full(N[j], v[0], dtype=np.int64)
            if j == 5:
                return np.array([v.sum()], dtype=np.int64)
            return incid[i, j] @ v
        m = {(0, 0): np.ones(1, dtype=np.int64)}
        for j in range(1, 6):
            numerator = np.zeros(N[j], dtype=np.int64)
            for i in range(j):
                lower = [k[j]*push(t, j, m[i, t]) for t in range(i, j)]
                m[i, j] = -sum(lower)
                rev = sum(x**a*v for a, v in enumerate(lower + [m[i, j]]))
                numerator += (-1)**(j-i)*rev
            assert np.all(numerator % (x-1) == 0)
            m[j, j] = numerator // (x-1)
        return int(m[5, 5][0])

    masks = list(range(1 << q)) if q == 3 else [(1 << s)-1 for s in range(q+1)]
    rows = {}
    nfull = 0
    for sm, dm, extra in product(masks, masks, (0, 1)):
        k = surviving(sm, dm, extra)
        if not k[5][0]:
            continue
        nfull += 1
        f, abc = flags(k)
        key = (sm.bit_count(), dm.bit_count(), extra)
        if key in rows:
            assert rows[key] == (f, abc)
        rows[key] = (f, abc)

    ranked = []
    for key, (f, (A, B, C)) in rows.items():
        assert min(A, B, C) > 0
        ranked.append((Fraction(B*B, 4*A*C), key, (A, B, C), B*B-4*A*C, f))
    ranked.sort()
    print("q, ambient levels, tested rank-five inputs, rank-five representatives:",
          q, N, nfull, len(rows), flush=True)
    print("below 1, equal 1, strictly between 1 and 2:",
          sum(r[0] < 1 for r in ranked), sum(r[0] == 1 for r in ranked),
          sum(1 < r[0] < 2 for r in ranked))
    print("minimum by |S| (|S|, finite direction count, extra bit; ratio):",
          [(r[1], str(r[0])) for s in range(1, q+1)
           for r in [min(v for v in ranked if v[1][0] == s)]])
    for ratio, key, abc, disc, f in ranked:
        if ratio != ranked[0][0] and disc >= 0:
            continue
        s, d, e = key
        k = surviving((1 << s)-1, (1 << d)-1, e)
        A, B, C = abc
        H = (A, 4*A+B, 6*A+2*B+C, 4*A+B, A)
        xs = (0, -1, 2, -2, 3)
        vals = tuple(kernel_value(k, x) for x in xs)
        assert vals == tuple(sum(c*x**i for i, c in enumerate(H)) for x in xs)
        print("key, ratio, gamma, discriminant:", key, ratio, abc, disc)
        print("flags in binary-mask order:", f)
        print("H ascending; independent signed-kernel values at", xs, ":", H, vals, flush=True)

for q in (3, 5):
    run(q)
```
