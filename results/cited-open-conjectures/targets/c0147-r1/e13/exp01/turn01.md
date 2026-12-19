```python
import hashlib
import math
import time
from collections import Counter
from functools import cache

import numpy as np

start = time.monotonic()
n, K = 12, 67
p1, p2 = 998244353, 469762049
bound = 4**n * math.factorial(n) // 2
assert 2 * bound < p1 * p2

def partitions(s, cap):
    if not s:
        yield ()
    for v in range(min(s, cap), 0, -1):
        for rest in partitions(s-v, v):
            yield (v,) + rest

P = list(partitions(n, n))
h = len(P)
assert h == 77
prefix = np.cumsum([mu + (0,)*(n-len(mu)) for mu in P], axis=1)
dom = np.all(prefix[:, None, :] >= prefix[None, :, :], axis=2)
targets = [np.flatnonzero(row) for row in dom]
assert all(t[0] == i for i, t in enumerate(targets))

cells = [[(v-j-1, 1+sum(w > j for w in mu[i+1:]))
          for i, v in enumerate(mu) for j in range(v)] for mu in P]
A = [sum(a for a, b in c) for c in cells]
B = [sum(b for a, b in c) for c in cells]
lengths = [1 << (a+K*b).bit_length() for a, b in zip(A, B)]
L = max(lengths)

# Alternant extraction of the Schur coefficients of p_rho.
delta = tuple(range(n-1, -1, -1))
@cache
def character(beta, rho):
    if not rho:
        return int(beta == delta)
    ans = 0
    for v in beta:
        u = v-rho[0]
        if u < 0 or u in beta:
            continue
        reduced = tuple(sorted((set(beta)-{v}) | {u}, reverse=True))
        ans += (-1)**sum(u < b < v for b in beta) * character(reduced, rho[1:])
    return ans

X = np.array([[character(tuple(b+v for b, v in zip(delta, mu+(0,)*(n-len(mu)))), rho)
               for rho in P] for mu in P], dtype=np.int64)
Z = [math.prod(r**v * math.factorial(v) for r, v in Counter(rho).items()) for rho in P]
fac = math.factorial(n)
assert np.array_equal((X * np.array([fac//z for z in Z])) @ X.T,
                      fac*np.eye(h, dtype=np.int64))
ii, jj = np.triu_indices(h)
products = np.ascontiguousarray(X[ii]*X[jj])
pairindex = np.empty((h, h), dtype=np.intp)
pairindex[ii, jj] = pairindex[jj, ii] = np.arange(len(ii))
assert int(np.abs(products).sum(axis=1).max()) * max(p1, p2) < 2**63
print("partitions, dominated, dominance zeros, transform length:",
      h, int(dom.sum()), h*h-int(dom.sum()), L, flush=True)

def powers(base, size, p):
    out = [1]*size
    for i in range(1, size):
        out[i] = out[i-1]*base % p
    return np.array(out, dtype=np.int64)

def invvec(v, p):
    assert np.all(v % p != 0)
    e, out = p-2, np.ones_like(v)
    while e:
        if e & 1:
            out = out*v % p
        e >>= 1
        if e:
            v = v*v % p
    return out

@cache
def reversal(size):
    rev = np.array([0], dtype=np.intp)
    while len(rev) < size:
        rev = np.concatenate((2*rev, 2*rev+1))
    return rev

def residues(p):
    q = 3*powers(pow(3, (p-1)//L, p), L, p) % p
    @cache
    def qp(e):
        if not e:
            return np.ones(L, dtype=np.int64)
        if e == 1:
            return q
        v = qp(e//2)
        v = v*v % p
        return v*q % p if e & 1 else v

    ratio = [None] + [(1-qp(K*r))*invvec((1-qp(r)) % p, p) % p
                      for r in range(1, n+1)]
    weights, hooks = [], []
    for mu, z, c in zip(P, Z, cells):
        w = np.full(L, pow(z, -1, p), dtype=np.int64)
        for r in mu:
            w = w*ratio[r] % p
        weights.append(w)
        w = np.ones(L, dtype=np.int64)
        for a, b in c:
            w = w*(1-qp(a+K*b)) % p
        assert np.all(w)
        hooks.append(w)
    weights = np.array(weights)
    qp.cache_clear()

    # With descending partition order and P_mac = T s, T is unit upper
    # triangular. Equation (2.1) gives G^{-1} = T^t D^{-1} T for the
    # Schur Gram matrix G. Pivot-row multipliers recover T itself.
    samples = [np.empty((size, len(t)), dtype=np.int32)
               for size, t in zip(lengths, targets)]
    strides = [L//size for size in lengths]
    batch = 128
    assert L % batch == 0 and all(batch % s == 0 for s in strides)
    for left in range(0, L, batch):
        right = left+batch
        ab = (products @ np.ascontiguousarray(weights[:, left:right])) % p
        g = ab[pairindex]
        for i, t in enumerate(targets):
            pivot = g[i, i] % p
            u = g[i, i+1:] % p
            mult = u*invvec(pivot, p) % p
            assert not np.any(mult[~dom[i, i+1:]])
            step = strides[i]
            out = samples[i][left//step:right//step]
            factor = hooks[i][left:right:step]
            out[:, 0] = factor
            if len(t) > 1:
                out[:, 1:] = (mult[t[1:]-i-1, ::step]*factor % p).T
            if i+1 < h:
                g[i+1:, i+1:] -= u[:, None, :]*mult[None, :, :] % p

    @cache
    def twiddle(size):
        return powers(pow(3, -(p-1)//size, p), size//2, p)
    @cache
    def untwist(size):
        return powers(pow(3, -1, p), size, p)*pow(size, -1, p) % p

    ans = []
    for i, (size, t) in enumerate(zip(lengths, targets)):
        v = samples[i][reversal(size)].astype(np.int64)
        size2 = 2
        while size2 <= size:
            slab = v.reshape(-1, size2, len(t))
            mid = size2//2
            lo = slab[:, :mid].copy()
            hi = slab[:, mid:]*twiddle(size2)[None, :, None] % p
            slab[:, :mid] = (lo+hi) % p
            slab[:, mid:] = (lo-hi) % p
            size2 *= 2
        v = v*untwist(size)[:, None] % p
        deg = np.arange(size)
        assert not np.any(v[(deg//K > B[i]) | (deg % K > A[i])])
        ans.append(v[K*np.arange(B[i]+1)[:, None]+np.arange(A[i]+1)])
    print("reconstructed modulo", p, "elapsed seconds", round(time.monotonic()-start, 1),
          flush=True)
    return ans

first = residues(p1)
second = residues(p2)
crtinv = pow(p1, -1, p2)
modulus = p1*p2
stats = [[0, 0, 0] for _ in range(3)]  # positive, zero, negative
nnz = maxabs = 0
digest = hashlib.sha256()
reference = None

def tally(kind, v, i, location):
    nonzero = int(np.count_nonzero(v))
    neg = int(np.count_nonzero(v < 0))
    if neg and not stats[kind][2]:
        idx = tuple(map(int, np.argwhere(v < 0)[0]))
        print("first negative; table, mu, lambda, parameters, remaining indices, value:",
              kind, P[i], P[targets[i][idx[0]]], location, idx[1:], int(v[idx]), flush=True)
    for j, count in enumerate((nonzero-neg, v.size-nonzero, neg)):
        stats[kind][j] += count

# Exact division of the specialized numerator by (1-q)^12 via prefix
# sums. Only use int64 for passes with a proved absolute-value bound.
def quotient(R, k, end):
    width, layers, cols = R.shape
    v = np.zeros((width, end+1), dtype=np.int64)
    for j in range(min(layers, end//k+1)):
        lo = k*j
        count = min(cols, end+1-lo)
        v[:, lo:lo+count] += R[:, j, :count]
    left = n
    while left:
        M = int(np.abs(v).max())
        if not M:
            break
        safe = 0
        while safe < left and M*math.comb(end+safe+1, safe+1) < 2**63:
            safe += 1
        if not safe:
            v = v.astype(object)
            for _ in range(left):
                np.cumsum(v, axis=1, out=v)
            break
        for _ in range(safe):
            np.cumsum(v, axis=1, out=v)
        left -= safe
    return v

for i, (a, b, t) in enumerate(zip(A, B, targets)):
    R = first[i] + p1*((second[i]-first[i])*crtinv % p2)
    R[R > modulus//2] -= modulus
    localmax = int(np.abs(R).max())
    assert localmax <= bound and localmax*(b+1) < 2**63
    assert np.array_equal(R, R[::-1, ::-1])  # n is even
    diag = np.zeros((b+1, a+1), dtype=np.int64)
    diag[0, 0] = 1
    for arm, leg1 in cells[i]:
        diag[leg1:, arm:] -= diag[:-leg1, :a+1-arm].copy()
    assert np.array_equal(R[:, :, 0], diag)
    nnz += int(np.count_nonzero(R))
    maxabs = max(maxabs, localmax)
    R = np.ascontiguousarray(R.transpose(2, 0, 1))
    digest.update(R.astype("<i8", copy=False).tobytes())

    for k in range(1, a+1):
        D = a+k*b-n
        v = quotient(R, k, D//2)
        tally(0, v, i, ("k", k))
        if k == 1:
            assert not np.any(v[1:])
        if P[i] == (4, 3, 2, 2, 1) and k == 2:
            j = list(t).index(P.index((3, 3, 2, 2, 2)))
            reference = int(v[j, 20])

    # s=x+y on the triangular grid; these same 12 specializations
    # give every fixed-r and variable-r Newton coefficient.
    fixed = []
    variable = np.zeros((n, n, len(t), b+1), dtype=object)
    for s in range(n):
        k = a+1+s
        D = a+k*b-n
        v = quotient(R, k, (b+1)*k-1)
        assert not np.any(v[:, D+1:])
        assert np.array_equal(v[:, :D+1], v[:, D::-1])
        grid = v.reshape(len(t), b+1, k)
        fixed.append(grid[:, :, :a].astype(object, copy=True))
        for x in range(s+1):
            variable[x, s-x] = grid[:, :, a+x]
    f = np.stack(fixed)
    del fixed
    for order in range(n):
        tally(1, f[0], i, ("Delta_y", order))
        if order+1 < n:
            f = np.diff(f, axis=0)
    for dy in range(n):
        line = variable[:n-dy, 0]
        for dx in range(n-dy):
            tally(2, line[0], i, ("Delta_x", dx, "Delta_y", dy))
            if dx+dy+1 < n:
                line = np.diff(line, axis=0)
        if dy+1 < n:
            variable = np.diff(variable, axis=1)
    if (i+1) % 20 == 0:
        print("certified tables processed:", i+1, "elapsed seconds",
              round(time.monotonic()-start, 1), flush=True)

print("nonzero numerator entries, maximum absolute entry:", nnz, maxabs)
print("SHA256, descending mu/lambda, then ascending j,i, signed little-endian int64:",
      digest.hexdigest())
print("direct, fixed-remainder, variable-remainder (positive, zero, negative):", stats)
print("reference mu=(4,3,2,2,1), lambda=(3,3,2,2,2), k=2, d=20:", reference)
print("all size-12 certificates passed:", all(row[2] == 0 for row in stats))
```
