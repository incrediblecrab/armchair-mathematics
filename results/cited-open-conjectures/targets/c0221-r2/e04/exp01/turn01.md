```python
from collections import deque
from fractions import Fraction
from functools import lru_cache
from math import prod
import numpy as np

P = 65537
r = (0, 0, 1, 2)

@lru_cache(None)
def comp(d):
    return tuple((i, j, k, d-i-j-k)
                 for i in range(d+1) for j in range(d-i+1)
                 for k in range(d-i-j+1))

@lru_cache(None)
def states(K, b):
    return tuple((a, u) for a in comp(K) for u in comp(b)
                 if all(u[j] <= r[j]+3*a[j] for j in range(4)))

def swap(z):
    return tuple((v[1], v[0], v[2], v[3]) for v in z)

def inc(v, j, h):
    return v[:j] + (v[j]+h,) + v[j+1:]

def assemble(K, sign):
    def keep(z):
        w = swap(z)
        return z < w or (sign == 1 and z == w)
    cols = [z for z in states(K, 4) if keep(z)]
    index = {}
    for i, z in enumerate(cols):
        index[z] = (i, 1)
        if z != swap(z):
            index[swap(z)] = (i, sign)
    rows, orders = [], []
    for s in range(1, 5):
        for h in range(min(3*s, 4)+1):
            for a, u in states(K-s, 4-h):
                if not keep((a, u)):
                    continue
                terms = []
                for j in range(4):
                    z = inc(a, j, s), inc(u, j, h)
                    if z in index:
                        i, e = index[z]
                        terms.append((i, e, r[j]+3*a[j]))
                rows.append(terms)
                orders.append(s)
    return len(cols), orders, rows

def weighted(row, f):
    d = {}
    for j, e, t in row:
        d[j] = d.get(j, 0) + e*f(t)
    return {j: c for j, c in d.items() if c}

def dense(rows, n):
    M = np.zeros((len(rows), n), dtype=np.int64)
    for i, row in enumerate(rows):
        for j, c in row.items():
            M[i, j] = c % P
    return M

def mod_elim(M, kernel=False):
    U = M.copy() % P
    m, n = U.shape
    ids = list(range(m))
    cs, vals = [], []
    for j in range(n):
        i = len(cs)
        nz = np.flatnonzero(U[i:, j])
        if not len(nz):
            continue
        k = i + int(nz[0])
        if i != k:
            U[[i, k]] = U[[k, i]]
            ids[i], ids[k] = ids[k], ids[i]
        t = int(U[i, j])
        vals.append(t)
        cs.append(j)
        U[i, j:] = U[i, j:]*pow(t, -1, P) % P
        k = i+1+np.flatnonzero(U[i+1:, j])
        if len(k):
            U[k, j:] = (U[k, j:] - U[k, j, None]*U[i, j:]) % P
    N = None
    if kernel:
        free = sorted(set(range(n)).difference(cs))
        N = np.zeros((n, len(free)), dtype=np.int64)
        N[free, np.arange(len(free))] = 1
        for i in reversed(range(len(cs))):
            j = cs[i]
            N[j] = -(U[i, j+1:] @ N[j+1:]) % P
        assert not np.any((M @ N) % P)
    return ids[:len(cs)], cs, vals, N

def ratio(a, b):
    if b == 1:
        return a
    if b == -1:
        return -a
    if isinstance(a, int) and isinstance(b, int) and a % b == 0:
        return a // b
    return Fraction(a, b)

def subtract(d, c, tail):
    for k, v in tail.items():
        w = d.get(k, 0) - c*v
        if w:
            d[k] = w
        else:
            d.pop(k, None)

def dot(row, v):
    return sum(c*v[k] for k, c in row.items() if v[k])

class ExactFactor:
    def __init__(self, rows, n):
        self.n, self.U, self.ops = n, {}, {}
        for i, row in enumerate(rows):
            d, hist = row.copy(), []
            while d:
                j = min(d)
                c = d.pop(j)
                if j not in self.U:
                    self.U[j] = {k: ratio(v, c) for k, v in d.items()}
                    self.ops[j] = (i, hist, c)
                    break
                hist.append((j, c))
                subtract(d, c, self.U[j])
        self.desc = sorted(self.U, reverse=True)

    def back(self, rhs, free=None):
        v = [0]*self.n
        if free is not None:
            v[free] = 1
        for j in self.desc:
            v[j] = rhs.get(j, 0) - dot(self.U[j], v)
        return v

    def T(self, B, x):
        rhs = {}
        for j, (i, hist, c) in self.ops.items():
            rhs[j] = ratio(-dot(B[i], x) - sum(t*rhs[k] for k, t in hist if rhs[k]), c)
        return self.back(rhs)

def minor_certificate(rows, orders, n, R, q):
    M = dense([weighted(row, lambda t: 1+q*t)
               for s, row in zip(orders, rows) if s <= 2], n)
    rs, cs, _, _ = mod_elim(M)
    if len(cs) <= R:
        return False
    rs, cs = rs[:R+1], cs[:R+1]
    perm, piv, vals, _ = mod_elim(M[np.ix_(rs, cs)])
    assert len(piv) == R+1
    parity = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:]) % 2
    det = (-1)**parity * prod(vals) % P
    print("ORIGINAL MINOR q, size, determinant mod 65537:", q, R+1, det)
    print("zero-based ordered row indices:", rs)
    print("zero-based ordered column indices:", cs, flush=True)
    return True

def check_lift(A, B, fac, Z):
    # Close ker(A) under the pivot-equation solution of A*T*x = -B*x.
    U, queue = {}, deque()
    def insert(v):
        d = {i: x for i, x in enumerate(v) if x}
        while d:
            j = min(d)
            c = d.pop(j)
            if j in U:
                subtract(d, c, U[j])
            else:
                tail = {k: ratio(t, c) for k, t in d.items()}
                U[j] = tail
                x = [0]*fac.n
                x[j] = 1
                for k, t in tail.items():
                    x[k] = t
                queue.append(x)
                return
    for z in Z:
        insert(z)
    while queue:
        x = queue.popleft()
        y = fac.T(B, x)
        for i, (a, b) in enumerate(zip(A, B)):
            err = dot(a, y) + dot(b, x)
            if err:
                return False, len(U), (i, err)
        insert(y)
    return True, len(U), None

jobs = []
for K in (4, 5):
    for sign in (1, -1):
        key = ((3+3*K-4, 4), sign)
        n, orders, rows = assemble(K, sign)
        A = [weighted(row, lambda t: 1) for row in rows]
        B = [weighted(row, lambda t: t) for row in rows]
        fac = ExactFactor(A, n)
        R = len(fac.U)
        Z = [fac.back({}, j) for j in range(n) if j not in fac.U]
        assert all(not dot(a, z) for z in Z for a in A)
        M3 = dense([a for s, a in zip(orders, A) if s == 1], n)
        _, piv3, _, N3 = mod_elim(M3, kernel=True)
        M6 = dense([weighted(row, lambda t: pow(1+t+3, -1, P))
                    for s, row in zip(orders, rows) if s == 2], n)
        _, piv6, _, _ = mod_elim((M6 @ N3) % P)
        screen = len(piv3)+len(piv6)
        print("degree/sign", key, "classical shape", (len(rows), n),
              "exact R/nullity", (R, n-R), "fixed order-3 kernel mod p", N3.shape[1],
              "order-6 rank on it", len(piv6), "q=1 stack rank mod p", screen, flush=True)
        if screen > R:
            assert minor_certificate(rows, orders, n, R, 1)
        else:
            jobs.append((key, A, B, fac, Z, rows, orders))

for key, A, B, fac, Z, rows, orders in jobs:
    ok, dim, err = check_lift(A, B, fac, Z)
    print("degree/sign", key, "exact full-pencil lift", ok,
          "generated span dimension", dim, "first residual", err, flush=True)
    if not ok:
        for q in range(2, 20):
            if minor_certificate(rows, orders, fac.n, len(fac.U), q):
                break
```
