```python
import itertools as it
import time
import numpy as np

start = time.monotonic()
perms = list(it.permutations(range(3)))
mul = [[perms.index(tuple(p[q[i]] for i in range(3))) for q in perms]
       for p in perms]
inv = [next(j for j in range(6) if mul[i][j] == 0) for i in range(6)]
bits = [[i for i in range(6) if m >> i & 1] for m in range(64)]
card = np.array([len(b) for b in bits], dtype=np.int16)
prod = np.array([[sum(1 << k for k in {mul[i][j] for i in a for j in b})
                  for b in bits] for a in bits], dtype=np.uint8)
imask = [sum(1 << inv[i] for i in a) for a in bits]
Dlist = [d for d in range(64) if not d & imask[d]]
assert Dlist == [0, 8, 16]

A = np.array([[0, 0, 25], [25, 8, 1], [0, 24, 8]], dtype=np.uint8)
R = A.copy()
for i, j, k in it.product(range(3), repeat=3):
    R[i, j] |= prod[A[i, k], A[k, j]]
Q = 2 * card[A] - card[R]
y = np.array([1, 3, 3], dtype=np.int16)
assert np.all(Q == -Q.T) and np.all(Q @ y == 0)
assert all(not int(A[i,j]) & imask[A[j,i]] for i,j in it.product(range(3), repeat=2))
print("seed quotient:", Q.tolist(), flush=True)

codes = np.arange(64**3, dtype=np.int32)
trip = np.stack((codes >> 12, (codes >> 6) & 63, codes & 63), axis=1).astype(np.uint8)
# B_i labels arcs from old layer i to the new layer. Right changes of
# frames send B_i to h^{-1} B_i g. Only changes fixing the seed are used.
canon = codes.copy()
for h in bits[25]:
    hi = 1 << inv[h]
    assert np.array_equal(prod[prod[hi, A], 1 << h], A)
    for g in range(6):
        f = prod[prod[hi, :], 1 << g].astype(np.int32)
        canon = np.minimum(canon, 4096*f[trip[:,0]] + 64*f[trip[:,1]] + f[trip[:,2]])
reps, mult = np.unique(canon, return_counts=True)

# C_j labels arcs back to old layer j. Its permitted values depend only on B_j.
allowed = [np.array([c for c in range(64) if not c & imask[b]], dtype=np.int32)
           for b in range(64)]
S, T = {}, {}
for d in Dlist:
    assert 2*card[d] == card[d | prod[d,d]]
    reach_s = trip | prod[trip, d]
    reach_t = trip | prod[d, trip]
    for i, j in it.product(range(3), repeat=2):
        reach_s[:, i] |= prod[A[i,j], trip[:,j]]
        reach_t[:, j] |= prod[trip[:,i], A[i,j]]
    S[d] = 2*card[trip] - card[reach_s]
    T[d] = 2*card[trip] - card[reach_t]

def det3(a,b,c, d,e,f, g,h,i):
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

def hit(M, tag):
    import sympy as sp
    # Recover an integer witness from a vertex of [I;M]w >= 1.
    mat = sp.Matrix(M.tolist())
    G = sp.eye(4).col_join(mat)
    for ix in it.combinations(range(8), 4):
        H = G.extract(ix, range(4))
        if H.det() == 0:
            continue
        w = H.inv() * sp.ones(4,1)
        if min(G*w) < 1:
            continue
        w *= sp.ilcm(*(a.q for a in w))
        bc, cc, d = map(int, tag)
        B, C = trip[bc], trip[cc]
        ext = np.zeros((4,4), dtype=np.uint8)
        ext[:3,:3], ext[:3,3], ext[3,:3], ext[3,3] = A, B, C, d
        adj = np.array([[bool(int(ext[i,j]) >> mul[inv[g]][k] & 1)
                         for j in range(4) for k in range(6)]
                        for i in range(4) for g in range(6)], dtype=np.int16)
        assert not np.any(adj * adj.T)
        sec = ((adj @ adj > 0) & (adj == 0)).astype(np.int16)
        v = np.repeat(np.array(list(map(int,w)), dtype=np.int64), 6)
        gap = (adj-sec) @ v
        assert min(gap) > 0
        print("HIT: masks", ext.tolist(), "weights", list(w),
              "gaps", gap.tolist(), flush=True)
        raise SystemExit
    raise AssertionError(("dual search incomplete", M.tolist(), tag.tolist()))

def check(M, tags):
    M = M.astype(np.int32)
    # Try the old left null vector with extra weight on the new layer.
    F = np.einsum("i,nij->nj", y, M[:,:3,:])
    assert np.all(F[:,:3] <= 0) and np.all(F[:,3] > 0)
    u = -M[:,3,3]
    assert np.all(u >= 0)
    ok = np.all(u[:,None]*F + F[:,3,None]*M[:,3,:] <= 0, axis=1)
    # A nonpositive quadratic form also precludes strictly positive gaps:
    # the old principal block is entrywise bounded by the skew matrix Q.
    s, t = M[:,:3,3], M[:,3,:3]
    for i in range(3):
        ok |= ((s[:,i] > 0) & (t[:,i] < 0) &
               np.all((-t[:,i,None])*s + s[:,i,None]*t <= 0, axis=1))
    M, tags = M[~ok], tags[~ok]
    if not len(M):
        return
    ok = np.any(np.all(M <= 0, axis=2), axis=1)
    M, tags = M[~ok], tags[~ok]
    # A nonzero nonnegative left dual has an extreme ray. On its positive
    # support of size k, k-1 independent column inequalities are tight.
    # Enumerate their signed minors; accept only after checking every column.
    for k in (2,3,4):
        for rows in it.combinations(range(4), k):
            for J in it.combinations(range(4), k-1):
                if not len(M):
                    return
                if k == 2:
                    a,b = rows
                    j, = J
                    v = np.stack((M[:,b,j], -M[:,a,j]), axis=1)
                elif k == 3:
                    j,l = J
                    v = np.cross(M[:,rows,j], M[:,rows,l])
                else:
                    minors = []
                    for z in range(4):
                        entries = [M[:,r,j] for r in rows if r != z for j in J]
                        minors.append((-1)**z * det3(*entries))
                    v = np.stack(minors, axis=1)
                sign = np.all(v > 0, axis=1) | np.all(v < 0, axis=1)
                if np.any(sign):
                    ii = np.flatnonzero(sign)
                    residual = np.einsum("ni,nij->nj", np.abs(v[ii]), M[ii][:,rows,:])
                    gone = ii[np.all(residual <= 0, axis=1)]
                    if len(gone):
                        keep = np.ones(len(M), dtype=bool)
                        keep[gone] = False
                        M, tags = M[keep], tags[keep]
    if len(M):
        hit(M[0], tags[0])

buf, labels, size = [], [], 0
named = after_col = after_row = 0
for bc, copies in zip(reps, mult):
    B = trip[bc]
    X, Y, Z = (allowed[b] for b in B)
    n = len(X)*len(Y)*len(Z)
    named += 3*int(copies)*n
    active = [d for d in Dlist if S[d][bc] @ y > 0]
    if not active:
        continue
    ids = (4096*X[:,None,None] + 64*Y[None,:,None] + Z[None,None,:]).ravel()
    for d in active:
        after_col += int(copies)*n
        t = T[d][ids]
        # The new diagonal is nonpositive, including after all cross returns.
        kept = np.any(t > 0, axis=1)
        cc = ids[kept]
        if not len(cc):
            continue
        after_row += int(copies)*len(cc)
        C = trip[cc]
        M = np.empty((len(cc),4,4), dtype=np.int16)
        for i,j in it.product(range(3), repeat=2):
            loss = prod[B[i], C[:,j]] & (63 ^ int(R[i,j]))
            M[:,i,j] = Q[i,j] - card[loss]
        back = np.full(len(cc), d | prod[d,d], dtype=np.uint8)
        for i in range(3):
            back |= prod[C[:,i], B[i]]
        M[:,3,3] = 2*card[d] - card[back]
        M[:,:3,3], M[:,3,:3] = S[d][bc], t[kept]
        buf.append(M)
        labels.append(np.stack((np.full_like(cc,bc), cc, np.full_like(cc,d)), axis=1))
        size += len(cc)
        if size >= 24000:
            check(np.concatenate(buf), np.concatenate(labels))
            buf, labels, size = [], [], 0
if size:
    check(np.concatenate(buf), np.concatenate(labels))
assert named == 3**19
print("No strict extension. Labeled tables:", named,
      "after column test:", after_col, "after new-row test:", after_row,
      "B-orbits:", len(reps), "seconds:", round(time.monotonic()-start,1))
```
