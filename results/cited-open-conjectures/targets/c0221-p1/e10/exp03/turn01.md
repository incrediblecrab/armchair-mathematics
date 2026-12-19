```python
import tempfile
from pathlib import Path
from functools import cache
from bisect import bisect_left
import numpy as np
from scipy import sparse
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

work = Path(tempfile.mkdtemp(prefix="g26_tails_"))
print("matrix directory:", work, flush=True)
p = 1009

@cache
def wedges(a, b, k=5, lo=(0, 0)):
    if k == 0:
        return ((),) if (a, b) == (0, 0) else ()
    if k == 1:
        return (((a, b),),) if (a, b) >= lo and (a+b)%2 == 0 else ()
    return tuple(
        ((x, y),) + s
        for x in range(lo[0], a//k + 1)
        for y in range(x % 2, b+1, 2)
        if (x, y) >= lo
        for s in wedges(a-x, b-y, k-1, (x, y+1))
    )

@cache
def deletions(x, y):
    return tuple((i, j) for i in range(x+1) for j in range(y+1)
                 if i+j > 0 and (i+j)%2 == 0)

def matrices(a, b):
    tails = [(1, 0), (0, 1)]
    alphas = tails + [(x, y) for x in range(a+1) for y in range(b+1)
                      if x+y >= 3 and (x+y)%2]
    cols = [(h, s) for h in alphas for s in wedges(a-h[0], b-h[1])]
    counts = [len(wedges(a-x, b-y)) for x, y in tails]
    n, t = len(cols), sum(counts)
    rowid = {}
    ri, ci, v0, v1 = [], [], [], []
    def add(key, c, sign, residual):
        ri.append(rowid.setdefault(key, len(rowid)))
        ci.append(c)
        v0.append(sign)
        v1.append(sign*residual)

    for c, (h, s) in enumerate(cols):
        for i, j in deletions(*h):
            hh = h[0]-i, h[1]-j
            add(((i, j), hh, s), c, 1, sum(hh))
        for k, (x, y) in enumerate(s):
            rest = s[:k] + s[k+1:]
            for i, j in deletions(x, y):
                z = x-i, y-j
                l = bisect_left(rest, z)
                if l < len(rest) and rest[l] == z:
                    continue
                add(((i, j), h, rest[:l]+(z,)+rest[l:]), c,
                    (-1)**(k-l), sum(z))

    def csr(v, rows, col, shape):
        m = sparse.coo_matrix((np.asarray(v, dtype=np.int64), (rows, col)),
                              shape=shape).tocsr()
        m.eliminate_zeros()
        return m

    A, B = [csr(v, ri, ci, (len(rowid), n)) for v in (v0, v1)]
    def lift(C):
        rows, js, vs = list(range(t)), list(range(t)), [1]*t
        for c in range(t, n):
            h, s = cols[c]
            beta = tails[0] if h[0] else tails[1]
            e = h[0]-beta[0], h[1]-beta[1]
            r = rowid[e, beta, s]
            inds, vals = C.indices[C.indptr[r]:C.indptr[r+1]], C.data[C.indptr[r]:C.indptr[r+1]]
            assert [(int(j), int(v)) for j, v in zip(inds, vals) if j >= t] == [(c, 1)]
            for j, v in zip(inds, vals):
                if j < t:
                    rows.append(c); js.append(j); vs.append(-v)
        return csr(vs, rows, js, (n, t))
    L0, L1 = lift(A), lift(B)
    M = [A@L0, A@L1+B@L0, B@L1]
    for m in M:
        m.eliminate_zeros()
    keep = sum(m.getnnz(axis=1) for m in M) > 0
    return counts, A, B, [m[keep].tocsr() for m in M]

def pivots(m):
    h = m.toarray() % p
    idx = np.arange(h.shape[0])
    rows, cols, det = [], [], 1
    for j in range(h.shape[1]):
        k = len(cols)
        nz = np.flatnonzero(h[k:, j])
        if not len(nz):
            continue
        i = k + nz[0]
        if i != k:
            h[[k, i]] = h[[i, k]]
            idx[[k, i]] = idx[[i, k]]
        d = int(h[k, j])
        det = det*d % p
        rows.append(int(idx[k])); cols.append(j)
        h[k, j:] = h[k, j:] * pow(d, -1, p) % p
        below = k+1 + np.flatnonzero(h[k+1:, j])
        h[below, j:] = (h[below, j:] - h[below, j, None]*h[k, j:]) % p
    return rows, cols, det

def domain(m):
    m = m.tocsr()
    data = {}
    for i in range(m.shape[0]):
        lo, hi = m.indptr[i:i+2]
        if hi > lo:
            data[i] = {int(j): ZZ(int(v)) for j, v in
                       zip(m.indices[lo:hi], m.data[lo:hi]) if v}
    return DomainMatrix(data, m.shape, ZZ)

for a, b in [(8, 7), (9, 8), (10, 9)]:
    counts, A, B, M = matrices(a, b)
    for name, m in zip(("A", "B", "M0", "M1", "M2"), (A, B, *M)):
        sparse.save_npz(work / f"{a}_{name}.npz", m)
    rr, cc, d0 = pivots(M[0])
    r1, c1, d1 = pivots(M[0]+M[1]+M[2])
    print("degree", (a,b), "tails", counts, "full", A.shape, "reduced", M[0].shape,
          "ranks mod 1009 at 0,1", (len(cc), len(c1)),
          "ordered pivot minor dets", (d0, d1), flush=True)
    H = domain(M[0][rr, :]).nullspace()
    assert H.shape == (sum(counts)-len(cc), sum(counts))
    assert (domain(M[0])*H.transpose()).is_zero_matrix
    print("certified rank over Q at 0:", len(cc), "integer kernel vectors:", H.shape[0],
          flush=True)
    if len(c1) > len(cc):
        k = len(cc)+1
        print("candidate minor, zero-based retained rows and tail columns:",
              r1[:k], c1[:k], flush=True)
```
