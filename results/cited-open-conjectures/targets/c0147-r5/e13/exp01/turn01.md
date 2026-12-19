```python
import os
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"

import math
import tempfile
from collections import Counter
from functools import cache
from itertools import accumulate
import numpy as np
from sympy import nextprime

mu = (6, 5, 4, 3, 2, 1)
n, A, B = 21, 35, 56

def partitions(m, cap):
    if not m:
        yield ()
    for i in range(min(m, cap), 0, -1):
        for tail in partitions(m-i, i):
            yield (i,) + tail

rho = list(partitions(n, n))
def dominated(lam):
    return all(a <= b for a, b in zip(accumulate(lam), accumulate(mu)))
lam = [v for v in rho if dominated(v)]
L, R = len(lam), len(rho)
assert (L, R) == (288, 792)
top = lam.index(mu)

@cache
def hooks(v, r):
    m = len(v)
    beta = tuple(x+m-1-i for i, x in enumerate(v))
    out = []
    for b in beta:
        c = b-r
        if c < 0 or c in beta:
            continue
        moved = sorted((set(beta)-{b}) | {c}, reverse=True)
        w = tuple(x-m+1+i for i, x in enumerate(moved))
        out.append((tuple(x for x in w if x),
                    (-1)**sum(c < x < b for x in beta)))
    return out

@cache
def char(v, cycle):
    if not cycle:
        return int(not v)
    return sum(sign*char(w, cycle[1:]) for w, sign in hooks(v, cycle[0]))

C = np.array([[char(v, u) for u in rho] for v in lam], dtype=np.int64)
char.cache_clear()
hooks.cache_clear()
z = [math.prod(r**m * math.factorial(m) for r, m in Counter(u).items())
     for u in rho]
weights = np.zeros((n+1, R), dtype=np.int64)
weights[0] = 1
for col, u in enumerate(rho):
    for r in u:
        weights[r:, col] -= weights[:-r, col].copy()

# The prescribed top Schur coefficient, from (1.1).
K = np.zeros((A+1, B+1), dtype=np.int64)
K[0, 0] = 1
for i, row in enumerate(mu):
    for j in range(row):
        a = row-j-1
        b = 1+sum(row2 > j for row2 in mu[i+1:])
        K[a:, b:] -= K[:A+1-a, :B+1-b].copy()

def gram_half(p):
    # S(z): p_u -> prod_i(1-z^u_i) p_u. Equation (2.1) becomes
    # S(q)X=S(t)Y, with Y zero on all strictly dominated Schur rows.
    # In character coordinates retain x_u=z_u[p_u]X, likewise for y.
    invz = np.array([pow(v, -1, p) for v in z], dtype=np.int64)
    proj = np.ascontiguousarray(((C % p)*invz % p).T, dtype=np.float64)
    chars = np.ascontiguousarray(C % p, dtype=np.float64)
    assert R*(p-1)**2 < 2**53  # Every floating-point dot is an exact integer.
    x = np.zeros((A+1, B//2+1, R), dtype=np.int64)
    y = np.zeros_like(x)
    out = np.zeros((*x.shape[:2], L), dtype=np.int64)
    for diag in range(A+B//2+1):
        a = np.arange(max(0, diag-B//2), min(A, diag)+1)
        b = diag-a
        delta = np.zeros((len(a), R), dtype=np.int64)
        for j in range(1, min(n, diag)+1):
            m = b >= j
            delta[m] += y[a[m], b[m]-j]*weights[j]
            m = a >= j
            delta[m] -= x[a[m]-j, b[m]]*weights[j]
        delta %= p
        sch = (delta.astype(np.float64) @ proj).astype(np.int64) % p
        sch[:, top] = K[a, b] % p
        out[a, b] = sch
        x[a, b] = (sch.astype(np.float64) @ chars).astype(np.int64) % p
        y[a, b] = (x[a, b]-delta) % p
    return out

p1, p2 = 1000003, 1000033
h1, h2 = gram_half(p1), gram_half(p2)
half = h1 + p1*((h2-h1)*pow(p1, -1, p2) % p2)
half = np.where(half > p1*p2//2, half-p1*p2, half)
assert np.array_equal(half[:, 28], -half[::-1, 28])
N = np.concatenate((half, -half[::-1, -2::-1]), axis=1)
assert np.array_equal(N[:, :, top], K)
nz = np.count_nonzero(half, axis=(0, 2)).tolist()
assert nz[:3] == [2517, 3000, 3443]

# Deterministically certify the integer lift, not just its CRT residues.
# Take Y=omega X(t,q). Conjugation reverses dominance and mu'=mu,
# so Y vanishes on the required rows. In character coordinates it
# suffices to check T_u(q,t)=sign(u)T_u(t,q), T_u=S(q)x_u.
sign = np.array([(-1)**(n-len(u)) for u in rho], dtype=np.int64)
bound = 2*L*int(np.max(np.abs(C)))*int(np.max(np.abs(N)))*2**n
modulus, p, primes = 1, p1, []
while modulus <= bound:
    assert L*(p-1)**2 < 2**53
    left = np.ascontiguousarray(N.reshape(-1, L) % p, dtype=np.float64)
    right = np.ascontiguousarray((C % p).T, dtype=np.float64)
    v = (left @ right).astype(np.int64).reshape(A+1, B+1, R) % p
    u = np.zeros((B+1, B+1, R), dtype=np.int64)
    for j in range(n+1):
        u[j:j+A+1] += v*weights[j]
    assert not np.any((u-u.swapaxes(0, 1)*sign) % p)
    modulus *= p
    primes.append(p)
    p = int(nextprime(p))
del u, v, left, right
print("exact Gram identity certified; bound, primes, modulus:", bound, primes, modulus)
print("half-layer nonzero counts:", nz)
print("half total, max abs:", sum(nz), int(np.max(np.abs(half))))

with tempfile.NamedTemporaryFile(prefix="stair6_gram_", suffix=".npz",
                                 dir=".", delete=False) as f:
    labels = np.array([v+(0,)*(n-len(v)) for v in lam], dtype=np.int8)
    np.savez_compressed(f, N=N, labels=labels)
    print("certified layers for band run:", f.name, flush=True)

for k in range(1, 8):
    D = A+B*k-n
    v = np.zeros((D+n+1, L), dtype=object)
    for j in range(B+1):
        v[j*k:j*k+A+1] += N[:, j]
    for _ in range(n):
        np.cumsum(v, axis=0, out=v)
    assert not np.any(v[D+1:])
    v = v[:D+1]
    assert np.array_equal(v, v[::-1])
    bad = np.argwhere(v < 0)
    print("k,D,positive,zero,negative,zero targets:", k, D,
          np.count_nonzero(v > 0), np.count_nonzero(v == 0),
          len(bad), np.count_nonzero(~np.any(v != 0, axis=0)))
    if len(bad):
        d, i = map(int, bad[0])
        print("candidate requiring separate specialized solve:", lam[i], k, d, v[d, i])
```
