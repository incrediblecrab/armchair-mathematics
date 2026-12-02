```python
from functools import lru_cache
from itertools import combinations
from collections import deque
from math import gcd
import numpy as np
from sympy.polys.matrices import DomainMatrix

p = 65537

@lru_cache(None)
def compositions(d, n):
    if n == 1:
        return ((d,),)
    return tuple((i,) + z for i in range(d + 1)
                 for z in compositions(d - i, n - 1))

# Encode a column (x-exponent,y-exponent) as 8*x+y; y never exceeds 4.
@lru_cache(None)
def canonical(w):
    a, b = tuple(sorted(w[:3])), tuple(sorted(w[3:]))
    if a == b:
        return a + b, 0
    return (a + b, 1) if a < b else (b + a, -1)

@lru_cache(None)
def reps(a, b):
    out = set()
    for x in compositions(a, 6):
        for y in compositions(b, 6):
            w, s = canonical(tuple(8*i+j for i, j in zip(x, y)))
            if s:
                out.add(w)
    return tuple(sorted(out))

def pivots(A):
    M = np.asarray(A % p, dtype=np.int64).copy()
    ids = np.arange(M.shape[0])
    rows, cols, dets = [], [], []
    det = 1
    for j in range(M.shape[1]):
        k = len(cols)
        hits = np.flatnonzero(M[k:, j])
        if not len(hits):
            continue
        i = k + int(hits[0])
        if i != k:
            M[[k, i]] = M[[i, k]]
            ids[[k, i]] = ids[[i, k]]
        pivot = int(M[k, j])
        det = det * pivot % p
        rows.append(int(ids[k]))
        cols.append(j)
        dets.append(det)
        ix = k + 1 + np.flatnonzero(M[k+1:, j])
        if len(ix):
            f = M[ix, j] * pow(pivot, -1, p) % p
            M[ix, j:] = (M[ix, j:] - f[:, None]*M[k, j:]) % p
    return rows, cols, dets

def pencil(a, b):
    B = reps(a, b)
    ix = {w: i for i, w in enumerate(B)}
    P = 9*np.eye(len(B), dtype=np.int64)
    for i, w in enumerate(B):
        for j, k in combinations(range(6), 2):
            z = list(w)
            z[j], z[k] = z[k], z[j]
            u, s = canonical(tuple(z))
            if s:
                P[i, ix[u]] -= s
    assert np.array_equal(P @ P, 6*P)
    _, keep, _ = pivots(P)
    assert 6*len(keep) == int(np.trace(P))
    H = P[:, keep]
    A0, A1 = [], []
    for dx in range(a+1):
        for dy in range(b+1):
            if dx + dy == 0:
                continue
            for w in reps(a-dx, b-dy):
                r = np.zeros(len(keep), dtype=np.int64)
                t = r.copy()
                for j, e in enumerate(w):
                    z = list(w)
                    z[j] += 8*dx + dy
                    u, s = canonical(tuple(z))
                    if s:
                        h = s*H[ix[u]]
                        r += h
                        t += (e//8 + e%8)*h
                A0.append(r)
                A1.append(t)
    return len(B), keep, np.array(A0), np.array(A1)

def dm(M):
    return DomainMatrix.from_list_sympy(*M.shape, M.tolist()).to_sparse()

def primitive(v):
    d = gcd(*(int(x) for x in v))
    return v // d if d > 1 else v

def test(a, b):
    ambient, keep, A0, A1 = pencil(a, b)
    m, n = A0.shape
    I, J, d0 = pivots(A0)
    F = sorted(set(range(n)) - set(J))
    print("bidegree", (a,b), "signed orbit dimension", ambient,
          "projected pencil shape", (m,n), flush=True)

    # A nonzero modular pivot minor gives the lower bound. Solve its rows
    # over Q and verify the resulting independent kernel vectors on ALL rows.
    rhs = np.column_stack((-A0[np.ix_(I,F)], -A1[I,:]))
    sol, den = dm(A0[np.ix_(I,J)]).solve_den(dm(rhs), method="rref")
    den = int(den)
    sol = np.array([[int(x) for x in row] for row in sol.to_list()], dtype=object)
    K = np.zeros((n,len(F)), dtype=object)
    K[J,:] = sol[:,:len(F)]
    K[F,:] = den*np.eye(len(F), dtype=object)
    U, V = A0.astype(object), A1.astype(object)
    assert den and not np.any(U @ K)
    print("exact classical rank/nullity", len(J), len(F),
          "classical pivot determinant mod p", d0[-1],
          "exact rank of A1 on classical kernel", dm(V @ K).rank(), flush=True)

    I1, J1, d1 = pivots(A0 + A1)
    print("q=1 rank mod 65537", len(J1), "pivot determinant", d1[-1], flush=True)
    if len(J1) > len(J):
        k = len(J)+1
        print("LOSS MINOR: projected basis uses original columns", keep,
              "minor rows", I1[:k], "minor projected columns", J1[:k],
              "determinant mod 65537", d1[k-1], flush=True)
        return

    # Seek an exact formal certificate, rather than infer equality from a sample.
    # On the pivot rows U*T = -den*V. Check this on all rows throughout
    # the smallest T-invariant rational subspace containing the columns of K.
    T = np.zeros((n,n), dtype=object)
    T[J,:] = sol[:,len(F):]
    basis, queue = {}, deque()
    def insert(v):
        v = primitive(v)
        while True:
            nz = np.flatnonzero(v)
            if not len(nz):
                return
            j = int(nz[0])
            if j not in basis:
                basis[j] = v
                queue.append(v)
                return
            z = basis[j]
            g = gcd(int(z[j]), int(v[j]))
            v = primitive((int(z[j])//g)*v - (int(v[j])//g)*z)

    for v in K.T:
        insert(v)
    while queue:
        v = queue.popleft()
        w = T @ v
        residual = U @ w + den*(V @ v)
        if np.any(residual):
            i = int(np.flatnonzero(residual)[0])
            print("formal lift obstruction: closure dimension so far", len(basis),
                  "first nonzero residual row/value", i, residual[i], flush=True)
            return
        insert(w)
    print("EXACT FORMAL EQUALITY: invariant closure dimension", len(basis),
          "formal rank/nullity", len(J), len(F),
          "lift = (I-q*T/den)^(-1) K", flush=True)

for degree in [(7,1), (4,4)]:
    test(*degree)
```
