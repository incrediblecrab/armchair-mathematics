```python
import numpy as np

# 2 = w, 3 = w+1, w^2 = w+1. Addition is XOR.
M = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]], dtype=np.uint8)
sq = np.array([0,1,3,2], dtype=np.uint8)
weights = 4 ** np.arange(8, -1, -1, dtype=np.int64)
I = np.eye(3, dtype=np.uint8)

def decode(k):
    return ((k[..., None] // weights) % 4).astype(np.uint8).reshape(k.shape + (3,3))

def pack(X):
    return X.reshape(X.shape[:-2] + (9,)) @ weights

def norm(X):
    v = X.reshape(X.shape[:-2] + (9,))
    first = np.take_along_axis(v, (v != 0).argmax(-1)[..., None], axis=-1)[..., 0]
    assert np.all(first != 0)
    return M[sq[first][..., None, None], X]

def star(X):
    return sq[X.swapaxes(-1,-2)]

def mm(X,Y):
    def term(k):
        return M[X[..., :, k, None], Y[..., None, k, :]]
    return term(0) ^ term(1) ^ term(2)

def det(X):
    v = np.zeros(X.shape[:-2], dtype=np.uint8)
    for j in range(3):
        p,q = (j+1)%3, (j+2)%3
        minor = M[X[...,1,p], X[...,2,q]] ^ M[X[...,1,q], X[...,2,p]]
        v ^= M[X[...,0,j], minor]
    return v

def inv(A):
    adj = np.empty_like(A)
    for i,j in np.ndindex(3,3):
        r,s = (j+1)%3, (j+2)%3
        p,q = (i+1)%3, (i+2)%3
        adj[i,j] = M[A[r,p],A[s,q]] ^ M[A[r,q],A[s,p]]
    X = M[sq[det(A)], adj]
    assert np.array_equal(mm(A,X), I)
    return X

def text(A):
    return "/".join("".join(map(str,row)) for row in A.tolist())

raw = decode(np.arange(4**9, dtype=np.int64))
v = raw.reshape(-1,9)
canon = v[np.arange(len(v)), (v != 0).argmax(1)] == 1
P = raw[canon & (det(raw) != 0)]
dets = det(P)
assert [int(np.sum(dets == d)) for d in (1,2,3)] == [20160]*3

def sparse_first(X):
    return X[np.lexsort((pack(X), np.count_nonzero(X, axis=(1,2))))]

S = sparse_first(P[dets == 1])
Sstar = star(S)
covered = np.zeros(4**9, dtype=bool)

def audit(A):
    aid = int(pack(A))
    images = pack(norm(mm(mm(S,A), Sstar)))
    ids, first = np.unique(images, return_index=True)
    assert aid in ids and not np.any(covered[ids])
    covered[ids] = True
    B = decode(ids)
    assert np.all(det(B) == det(A))
    K = inv(star(A))
    row = pack(norm(mm(mm(B,K), star(B))))
    assert np.all(np.isin(row,ids)) and row[np.searchsorted(ids,aid)] == aid
    distinct = len(np.unique(row))

    c2 = mm(A,K)
    h = I.copy()
    for j in range(1,20161):
        h = norm(mm(h,c2))
        if np.array_equal(h,I):
            break
    else:
        raise AssertionError("power did not return to identity")

    print(f"d={det(A)} A={text(A)} order={2*j} size={len(ids)} "
          f"row_image={distinct} preimages_of_A={np.sum(row == aid)}")
    if distinct < len(ids):
        ia = int(np.searchsorted(ids,aid))
        others = np.flatnonzero((row == aid) & (ids != aid))
        if len(others):
            i = ia
            k = min(others, key=lambda x: (np.count_nonzero(B[x]), first[x]))
        else:
            seen = {}
            for k in np.argsort(first):
                z = int(row[k])
                if z in seen:
                    i = seen[z]
                    break
                seen[z] = k
        assert i != k and row[i] == row[k]
        T,U = (I if idx == ia else S[first[idx]] for idx in (i,k))
        for t,b in ((T,B[i]),(U,B[k])):
            assert det(t) == 1 and np.array_equal(norm(mm(mm(t,A),star(t))), b)
        print(f"  B={text(B[i])} C={text(B[k])} common={text(decode(row[i]))} "
              f"t_B={text(T)} t_C={text(U)}")
    else:
        print("  LATIN SURVIVOR", text(A))
    return ids, row, distinct

pairs = survivors = 0
for A in sparse_first(P[dets == 2]):
    if covered[int(pack(A))]:
        continue
    ids, row, count = audit(A)
    ids2, row2, count2 = audit(sq[A])
    conjugate_ids = pack(sq[decode(ids)])
    order = np.argsort(conjugate_ids)
    assert np.array_equal(ids2, conjugate_ids[order])
    assert np.array_equal(row2, pack(sq[decode(row)])[order])
    assert count2 == count
    pairs += 1
    survivors += 2 * (count == len(ids))

assert np.array_equal(np.flatnonzero(covered), np.sort(pack(P[dets != 1])))
print(f"TOTAL: {2*pairs} classes, {int(covered.sum())} matrices, {survivors} latin survivors")
```
