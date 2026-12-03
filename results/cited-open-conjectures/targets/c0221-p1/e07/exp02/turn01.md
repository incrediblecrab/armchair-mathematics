```python
from bisect import bisect_left
from collections import Counter
from functools import cache
from math import gcd
import numpy as np
from sympy import Matrix

degrees = [(5, 5), (6, 5), (6, 6), (7, 6)]
p = 1009

def words(a):
    if len(a) == 6:
        yield a
    else:
        for i in range(a[-1] + 2):
            yield from words(a + (i,))

cat = Counter((sum(a), sum(a[i] - a[j] in (0, 1)
                           for i in range(6) for j in range(i+1, 6)))
              for a in words((0,)))
print("Dyck paths:", sum(cat.values()), "coefficients:", [cat[b] for b in degrees], flush=True)

@cache
def wedges(x, y, k=6, lo=(0, 0)):
    if k == 1:
        return (((x, y),),) if (x, y) >= lo else ()
    return tuple(((i, j),) + tail
                 for i in range(lo[0], x//k + 1)
                 for j in range(lo[1] if i == lo[0] else 0, y + 1)
                 for tail in wedges(x-i, y-j, k-1, (i, j+1)))

def stack(x, y):
    src = wedges(x, y)
    rows = [(u, v, w) for u in range(x+1) for v in range(y+1)
            if 0 < u+v <= x+y-8 for w in wedges(x-u, y-v)]
    ix = {key: k for k, key in enumerate(rows)}
    A = np.zeros((len(rows), len(src)), dtype=np.int64)
    B = np.zeros_like(A)
    for c, w in enumerate(src):
        for k, (i, j) in enumerate(w):
            rest = w[:k] + w[k+1:]
            for u in range(i+1):
                for v in range(j+1):
                    if not 0 < u+v <= x+y-8:
                        continue
                    dest = (i-u, j-v)
                    l = bisect_left(rest, dest)
                    if l < 5 and rest[l] == dest:
                        continue
                    r = ix[u, v, rest[:l] + (dest,) + rest[l:]]
                    sign = 1 if (k-l) % 2 == 0 else -1
                    A[r, c] += sign
                    B[r, c] += sign * sum(dest)
    return A, B

def pivots(M):
    M = M % p
    ids = list(range(M.shape[0]))
    cols, dets = [], [1]
    for j in range(M.shape[1]):
        k = len(cols)
        nz = np.flatnonzero(M[k:, j])
        if not len(nz):
            continue
        i = k + int(nz[0])
        M[[k, i]] = M[[i, k]]
        ids[k], ids[i] = ids[i], ids[k]
        a = int(M[k, j])
        dets.append(dets[-1]*a % p)
        f = (M[k+1:, j] * pow(a, -1, p)) % p
        M[k+1:, j:] = (M[k+1:, j:] - f[:, None]*M[k, j:]) % p
        cols.append(j)
    return ids[:len(cols)], cols, dets

def primitive(v):
    g = gcd(*v)
    return v // g if g > 1 else v

def test(b):
    A, B = stack(*b)
    m, n = A.shape
    r = n - cat[b]
    R, P, det0 = pivots(A)
    R2, P2, det2 = pivots(A+2*B)
    print(b, "rows,columns:", (m, n), "ranks mod 1009 at 0,2:",
          (len(P), len(P2)), "classical rank:", r, flush=True)
    if len(P2) > r:
        k = r+1
        print("COUNTEREXAMPLE:", b, "q=2, prime=1009, zero-based minor",
              "rows", R2[:k], "columns", P2[:k], "det", det2[k], flush=True)
        return
    assert len(P) == r
    F = sorted(set(range(n)) - set(P))
    W = Matrix(A[np.ix_(R, P)].tolist()).to_DM().to_sparse()
    inv, den = W.inv_den(method="rref")
    d = int(den)
    J = np.array([[int(a) for a in row] for row in inv.to_Matrix().tolist()], dtype=object)
    A, B = A.astype(object), B.astype(object)
    AP, BP = A[:, P], B[:, P]
    assert np.array_equal(J @ AP[R, :], d*np.eye(r, dtype=object))
    H = np.zeros((n, len(F)), dtype=object)
    H[F, :] = d*np.eye(len(F), dtype=object)
    H[P, :] = -J @ A[np.ix_(R, F)]
    assert not np.any(A @ H)
    BH = B @ H
    S = -J @ BH[R, :]
    L = -J @ BP[R, :]
    if np.any(AP @ S + d*BH):
        print("Nonzero first-order obstruction", b, flush=True)
        return

    # Certify that (AP L + d BP) annihilates the entire L-invariant span of S.
    basis, queue = {}, []
    def add(v):
        v = primitive(v)
        while True:
            nz = np.flatnonzero(v)
            if not len(nz):
                return
            i = int(nz[0])
            if i not in basis:
                basis[i] = v
                queue.append(v)
                return
            z = basis[i]
            g = gcd(z[i], v[i])
            v = primitive((z[i]//g)*v - (v[i]//g)*z)

    for s in S.T:
        add(s)
    k = 0
    while k < len(queue):
        v = queue[k]
        w = L @ v
        if np.any(AP @ w + d*(BP @ v)):
            print("Nonzero higher-order obstruction", b, "at state", k, flush=True)
            return
        add(w)
        k += 1
    print("FORMAL EQUALITY", b, "rank", r, "nullity", len(F),
          "free columns (zero-based)", F, "pivot minor at 0 mod 1009", det0[-1],
          "Krylov span dimension", k, "both exact residuals zero", flush=True)

for b in degrees:
    test(b)
```
