```python
from collections import defaultdict
from functools import cache
from math import gcd
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix

p = 1009

@cache
def parts(n, bound):
    if n == 0:
        return ((),)
    return tuple((i,) + t for i in range(min(n, bound), 0, -1)
                 for t in parts(n-i, i))

def exps(mu):
    return tuple(i+a for i, a in enumerate(reversed(mu + (0,)*(4-len(mu)))))

@cache
def four(s):
    return tuple(exps(mu) for mu in parts(s, s) if len(mu) <= 4)

@cache
def states(s):
    return sorted((a, b) for i in range(s+1)
                  for a in four(i) for b in four(s-i))

@cache
def moves(ab, k):
    out = []
    for side, t in enumerate(ab):
        for i, a in enumerate(t):
            h = a+k
            if h in t:
                continue
            u = tuple(sorted(t[:i] + t[i+1:] + (h,)))
            sign = (-1)**sum(a < z < h for z in t)
            target = (u, ab[1]) if side == 0 else (ab[0], u)
            out.append((target, a, sign))
    return tuple(out)

def pivots(M):
    E = np.array(M, dtype=np.int64) % p
    ids = list(range(E.shape[0]))
    cols, det = [], 1
    for j in range(E.shape[1]):
        r = len(cols)
        nz = np.flatnonzero(E[r:, j])
        if not len(nz):
            continue
        i = r + int(nz[0])
        E[[r, i]] = E[[i, r]]
        ids[r], ids[i] = ids[i], ids[r]
        v = int(E[r, j])
        det = det*v % p
        factors = E[r+1:, j] * pow(v, -1, p) % p
        E[r+1:, j:] = (E[r+1:, j:] - factors[:, None]*E[r, j:]) % p
        cols.append(j)
    rows = ids[:len(cols)]
    inv = sum(x > y for i, x in enumerate(rows) for y in rows[i+1:])
    return rows, cols, det * (-1)**(inv % 2) % p  # determinant in sorted row order

labels = sorted((mu, lam) for s in range(9) for mu in parts(s, s)
                if len(mu) <= 4 and max(mu, default=0) <= 4
                for lam in parts(9-s, 9-s) if len(lam) <= 8)
assert len(labels) == 217
labels.append(((), (1,)*9))
rows = states(9)
rowid = {ab:i for i, ab in enumerate(rows)}
assert len(rows) == 224

def word_matrix(q):
    M = np.zeros((224, 218), dtype=np.int64)
    for j, (mu, lam) in enumerate(labels):
        f = {(exps(mu), exps(())): 1}
        for k in reversed(lam):
            g = defaultdict(int)
            for ab, c in f.items():
                for target, a, sign in moves(ab, k):
                    g[target] += c*sign*(1+q*a)
            f = {ab:c % p for ab, c in g.items() if c % p}
        for ab, c in f.items():
            M[rowid[ab], j] = c
    return M

increased = False
for q in (0, 1, 2):
    R, C, det = pivots(word_matrix(q))
    print("q, truncated rank, augmented rank, sorted pivot minor mod 1009:",
          q, sum(j < 217 for j in C), len(C), det,
          "omitted zero-based rows:", sorted(set(range(224))-set(R)), flush=True)
    increased |= len(C) == 218

# If the samples tie, seek seven independent formal harmonics. Use dual
# alternant coordinates supported on exponents <= 7, split by block swap.
def lift_certificate(eps):
    def canonical(ab):
        return ab[0] <= ab[1] if eps == 1 else ab[0] < ab[1]

    def capped(ab):
        return max(ab[0][-1], ab[1][-1]) <= 7

    targets = [ab for ab in rows if capped(ab) and canonical(ab)]
    index = {ab:i for i, ab in enumerate(targets)}
    sources = [(k, ab) for k in range(1, 8) for ab in states(9-k)
               if capped(ab) and canonical(ab)]
    A = np.zeros((len(sources), len(targets)), dtype=np.int64)
    B = np.zeros_like(A)
    for i, (k, ab) in enumerate(sources):
        for target, a, sign in moves(ab, k):
            if not capped(target):
                continue
            if target[0] > target[1]:
                target = target[::-1]
                sign *= eps
            if target in index:
                j = index[target]
                A[i, j] += sign
                B[i, j] += sign*a

    R, P, minor = pivots(A)
    r = len(P)
    F = sorted(set(range(len(targets)))-set(P))
    W = sp.Matrix(A[np.ix_(R, P)].tolist())
    N, h = DomainMatrix.from_Matrix(W).convert_to(sp.ZZ).inv_den()
    N = np.array([[int(x) for x in line] for line in N.to_Matrix().tolist()],
                 dtype=object)
    h = int(h)
    g = abs(h)
    for x in N.flat:
        g = gcd(g, x)
    h, N = h//g, N//g
    A, B = A.astype(object), B.astype(object)
    assert np.array_equal(A[np.ix_(R, P)] @ N, h*np.eye(r, dtype=object))

    H = np.zeros((len(targets), len(F)), dtype=object)
    H[F, :] = h*np.eye(len(F), dtype=object)
    H[P, :] = -N @ A[np.ix_(R, F)]
    AP, BP = A[:, P], B[:, P]
    BH = B @ H
    U = -N @ BH[R, :]
    T = -N @ BP[R, :]
    L = AP @ T + h*BP
    print("swap, pencil shape, classical pivot rank, minor mod 1009, free, h:",
          eps, A.shape, r, minor, len(F), h, flush=True)

    if np.any(A @ H) or np.any(h*BH + AP @ U):
        print("Classical or first-order residual nonzero", flush=True)
        return 0
    V = U
    for j in range(r):
        if np.any(L @ V):
            print("Nonzero higher residual at Krylov power", j, flush=True)
            return 0
        V = T @ V
    # Cayley-Hamilton now gives L T^j U=0 for every j>=0. Add
    # q*(hI-qT)^(-1)*U on the pivot coordinates of H.
    print("Exact integer residuals zero through Krylov power", r-1, flush=True)
    return len(F)

if not increased:
    print("Certified independent Q(q)-harmonics:",
          lift_certificate(1) + lift_certificate(-1), flush=True)
```
