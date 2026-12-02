```python
import gzip
import json
import math
import os
import tempfile
from functools import lru_cache

import numpy as np
import sympy as sp

work = tempfile.mkdtemp(prefix="centroid7-", dir=".")
print("artifact directory:", work, flush=True)

children, size = [], []
def forests(m, lo=0):
    if m == 0:
        yield ()
        return
    for i in range(lo, len(size)):
        if size[i] > m:
            break
        for tail in forests(m - size[i], i):
            yield (i,) + tail

for s in range(1, 8):
    layer = list(forests(s - 1))
    children.extend(layer)
    size.extend([s] * len(layer))
assert [size.count(i) for i in range(1, 8)] == [1, 1, 2, 4, 9, 20, 48]

one = np.array([1], dtype=object)
zero = np.array([0], dtype=object)
def add(a, b):
    c = np.zeros(max(len(a), len(b)), dtype=object)
    c[:len(a)] += a
    c[:len(b)] += b
    return c
def mul(a, b):
    return np.convolve(a, b)
def shift(a, j):
    return np.concatenate((np.zeros(j, dtype=object), a))

@lru_cache(None)
def D(j):
    if j == 0:
        return one
    return add(D(j-1), -shift(D(j-1), j))

@lru_cache(None)
def gauss(n, i):
    if i == 0 or i == n:
        return one
    return add(gauss(n-1, i-1), shift(gauss(n-1, i), i))

# W[u][i] = D_i [t^i] R_u. Products in this normalization
# acquire the Gaussian binomial D_(i+j)/(D_i D_j).
W = []
for u, ch in enumerate(children):
    a = [one]
    for v in ch:
        b = [zero] * (len(a) + len(W[v]) - 1)
        for i, ai in enumerate(a):
            for j, wj in enumerate(W[v]):
                b[i+j] = add(b[i+j], mul(gauss(i+j, i), mul(ai, wj)))
        a = b
    s = size[u]
    assert len(a) == s
    top = zero
    for i, ai in enumerate(a):
        top = add(top, mul(ai, mul(gauss(s, i), D(s-i-1))))
    W.append(a + [-top])

def primitive_columns(a):
    for j in range(a.shape[1]):
        g = math.gcd(*map(int, a[:, j]))
        assert g
        if g != 1:
            a[:, j] //= g
    return a

def kernel(a):
    cols = a.shape[1]
    dm = sp.Matrix(a.tolist()).to_DM()
    red, den, piv = dm.rref_den()
    piv = list(piv)
    free = [j for j in range(cols) if j not in piv]
    z = np.zeros((cols, len(free)), dtype=object)
    rr = red.to_list()
    for t, j in enumerate(free):
        z[j, t] = int(den)
        for i, p in enumerate(piv):
            z[p, t] = -int(rr[i][j])
    return primitive_columns(z), piv

def pack(polys, degree):
    a = np.zeros((degree+1, len(polys)), dtype=object)
    for j, f in enumerate(polys):
        assert not any(f[degree+1:])
        t = min(len(f), degree+1)
        a[:t, j] = f[:t]
    return a

x = sp.Symbol("q")
@lru_cache(None)
def cyclo(r):
    return tuple(map(int, reversed(sp.cyclotomic_poly(r, x, polys=True).all_coeffs())))

def divrem(a, f):
    h = len(f)-1
    nz = [(i, f[i]) for i in range(h) if f[i]]
    b = a.copy()
    for j in range(len(b)-1, h-1, -1):
        for i, c in nz:
            b[j-h+i] -= c * b[j]
    return b[h:], b[:h]

def residue(a, k, r):
    f = cyclo(r)
    for _ in range(k//r):
        a, rem = divrem(a, f)
        assert not np.any(rem), (k, r, "uncancelled denominator")
    return divrem(a, f)[1]

def full_mod(a, p=1000003):
    nr, nc = a.shape
    if nr < nc:
        return False
    b = np.array(a % p, dtype=np.int64)
    for j in range(nc):
        inds = np.flatnonzero(b[j:, j])
        if not len(inds):
            return False
        i = j + int(inds[0])
        b[[j, i]] = b[[i, j]]
        if j+1 < nr:
            factors = b[j+1:, j] * pow(int(b[j, j]), -1, p) % p
            b[j+1:, j:] = (b[j+1:, j:] - factors[:, None] * b[j, j:]) % p
    return True

def totients(limit):
    phi = list(range(limit+1))
    for p in range(2, limit+1):
        if phi[p] == p:
            for j in range(p, limit+1, p):
                phi[j] -= phi[j]//p
    return phi

def save(name, value):
    with gzip.open(os.path.join(work, name + ".json.gz"), "wt") as f:
        json.dump(value, f, separators=(",", ":"), default=int)

save("types", children)
H = [[zero] for _ in children]
E, _ = kernel(np.array([size], dtype=object))
nullities = [E.shape[1]]
exceptions = []
for k in range(1, 25):
    degree = k*(k-1)//2
    for u, s in enumerate(size):
        h = k*W[u][k] if k <= s else zero
        for i in range(1, min(k-1, s)+1):
            h = add(h, -mul(gauss(k, i), mul(W[u][i], H[u][k-i])))
        H[u].append(h)
    A = pack([h[k] for h in H], degree)  # columns k D_k [t^k]log R_u
    Q = A @ E
    Z, piv = kernel(Q)
    newE = primitive_columns(E @ Z)
    assert not np.any(A @ newE)
    g = len(piv)
    save("A"+str(k), A.tolist())
    save("E"+str(k-1), E.tolist())
    found = []
    tested = 0
    if g:
        # phi(r)^2 >= r/2, by the prime-power product formula.
        limit = max(7, k, 2*degree**2)
        phi = totients(limit)
        for r in range(max(1, 24-k), limit+1):
            if r > max(7, k) and phi[r] > degree:
                continue
            tested += 1
            if r <= 7:
                Er = E
            else:
                M = residue(Q[:, piv], k, r)
                if full_mod(M):
                    continue
                if len(kernel(M)[1]) == g:
                    continue
                Mr = residue(Q, k, r)
                Zr, _ = kernel(Mr)
                Er = primitive_columns(E @ Zr)
                assert not np.any(Mr @ Zr)
            extra = Er.shape[1] - newE.shape[1]
            assert extra > 0
            found.append((r+k, r, extra, Er.shape[1]))
            exceptions.append((k, r+k, r, extra, Er.shape[1]))
            save(f"K{k}r{r}", Er.tolist())
    E = newE
    nullities.append(E.shape[1])
    print("k, nullity, orders tested, exceptional (n,r,extra,dim):",
          k, E.shape[1], tested, found, flush=True)
    if E.shape[1] == 0:
        break
assert E.shape[1] == 0
save("summary", [nullities, exceptions])
print("nullities:", nullities, "exception count:", len(exceptions))
```
