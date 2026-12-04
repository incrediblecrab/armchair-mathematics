```python
import math
import tempfile
import time
from functools import cache
from pathlib import Path

import numpy as np
from sympy import nextprime, primitive_root

work = Path(tempfile.mkdtemp(prefix="schur_cert_"))
print("Certificate directory:", work, flush=True)
start = time.monotonic()

@cache
def parts(n, cap):
    if n == 0:
        return ((),)
    return tuple((a,) + b for a in range(1, min(n, cap) + 1)
                 for b in parts(n - a, a))

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    r, h = rho[0], len(lam)
    beta = tuple(v + h - i - 1 for i, v in enumerate(lam))
    ans = 0
    for b in beta:
        c = b - r
        if c < 0 or c in beta:
            continue
        moved = sorted((set(beta) - {b}) | {c}, reverse=True)
        nu = tuple(v for i, x in enumerate(moved) if (v := x - h + i + 1))
        ans += (-1)**sum(c < x < b for x in beta) * chi(nu, rho[1:])
    return ans

def cells(mu):
    return [(v - j, 1 + sum(w >= j for w in mu[i+1:]))
            for i, v in enumerate(mu) for j in range(1, v + 1)]

def dominates(mu, lam):
    return all(sum(mu[:i]) >= sum(lam[:i])
               for i in range(1, max(len(mu), len(lam)) + 1))

def inv_vand(nodes, p):
    s = len(nodes)
    f = [1]
    for x in nodes:
        f = [((f[i-1] if i else 0) - x * (f[i] if i < len(f) else 0)) % p
             for i in range(len(f) + 1)]
    inv = np.empty((s, s), dtype=np.int64)
    for j, x in enumerate(nodes):
        h = [0] * s
        h[-1] = 1
        for i in range(s-2, -1, -1):
            h[i] = (f[i+1] + x*h[i+1]) % p
        den = 0
        for y in reversed(h):
            den = (den*x + y) % p
        inv[:, j] = np.asarray(h, dtype=np.int64) * pow(den, -1, p) % p
    V = np.array([[pow(x, i, p) for i in range(s)] for x in nodes], dtype=np.int64)
    assert np.array_equal(V @ inv % p, np.eye(s, dtype=np.int64))
    return inv

def reconstruct_mod(n, ps, cs, bounds, X, z, p):
    m = len(ps)
    g = int(primitive_root(p))
    N = 1 + max(max(v) for v in bounds)
    nodes = [pow(g, j+1, p) for j in range(N)]
    xp = np.array([[pow(x, a, p) for a in range(n+1)] for x in nodes],
                  dtype=np.int64)
    products = np.ones((N, m), dtype=np.int64)
    for j, rho in enumerate(ps):
        for r in rho:
            products[:, j] = products[:, j] * (1-xp[:, r]) % p
    dual = np.array([[pow(int(v)*zz % p, -1, p) for v, zz in zip(row, z)]
                     for row in products], dtype=np.int64)
    data = [np.empty((B+1, T+1, j+1), dtype=np.int64)
            for j, (B, T) in enumerate(bounds)]
    for ix in range(1 + max(B for B, T in bounds)):
        required = [j for j, (B, T) in enumerate(bounds) if ix <= B]
        nt = 1 + max(bounds[j][1] for j in required)
        h = max(required) + 1
        w = dual[:nt] * products[ix] % p
        # s_lambda = sum_rho chi(lambda,rho) p_rho/z_rho, then (2.1).
        G = ((X[None, :h, :] * w[:, None, :] % p) @ X[:h].T) % p
        U = np.zeros_like(G)
        L = np.zeros_like(G)
        for j in range(h):
            U[:, j, j] = 1
            if j:
                U[:, j:j+1, :j] = -(L[:, j:j+1, :j] @ U[:, :j, :j]) % p
            v = (G[:, j:, :j+1] @ U[:, j, :j+1, None])[:, :, 0] % p
            pivot_inv = np.array([pow(int(a), -1, p) for a in v[:, 0]], dtype=np.int64)
            L[:, j:, j] = v * pivot_inv[:, None] % p
        for j in required:
            ntj = bounds[j][1]+1
            pref = np.ones(ntj, dtype=np.int64)
            for a, l in cs[j]:
                pref = pref * (1 - xp[ix, a] * xp[:ntj, l] % p) % p
            data[j][ix] = U[:ntj, j, :j+1] * pref[:, None] % p
    invs = {d: inv_vand(nodes[:d+1], p) for d in {d for v in bounds for d in v}}
    for j, (B, T) in enumerate(bounds):
        y = (invs[B] @ data[j].reshape(B+1, -1) % p).reshape(data[j].shape)
        data[j] = invs[T] @ y % p
    return data

def signed_crt(arrays, primes):
    p = primes[0]
    x = np.where(arrays[0] > p//2, arrays[0]-p, arrays[0])
    if all(np.array_equal(x % r, y) for r, y in zip(primes[1:], arrays[1:])):
        return x
    x = x.astype(object)
    M = p
    for r, y in zip(primes[1:], arrays[1:]):
        x += M * (((y-x) % r) * pow(M, -1, r) % r)
        M *= r
    return (x + M//2) % M - M//2

def check_shape(n, mu, lams, F, counts):
    B, T, _ = F.shape
    B -= 1
    T -= 1
    m = len(lams)
    samples = {}
    F = F.astype(object)
    for k in range(1, B+n+2):
        top = B + k*T
        D = top - n
        size = max(top+1, (T+1)*k if k > B else 0)
        A = np.zeros((m, size), dtype=object)
        for i in range(T+1):
            A[:, k*i:k*i+B+1] += F[:, i, :].T
        for _ in range(n):
            np.cumsum(A, axis=1, out=A)
        assert not np.any(A[:, D+1:] != 0), ("division remainder", mu, k)
        if k == 1:
            assert not np.any(A[:-1] != 0) and lams[-1] == mu
        if k <= B:
            C = A[:, :D+1]
            counts["finite_polys"] += m
            counts["zero_polys"] += int(np.sum(np.all(C == 0, axis=1)))
            counts["finite_coeffs"] += C.size
            counts["positive_coeffs"] += int(np.count_nonzero(C > 0))
            neg = np.argwhere(C < 0)
            if neg.size:
                l, d = map(int, neg[0])
                raise ArithmeticError(("full coefficient; independently verify", mu,
                                       lams[l], k, d, C[l, d]))
        else:
            samples[k] = A[:, :(T+1)*k].reshape(m, T+1, k)
        if n == 12 and mu == (5,4,2,1) and k == 3:
            lam = (3,3,2,2,1,1)
            row = A[lams.index(lam), :D+1]
            support = np.flatnonzero(row)
            if len(support):
                d = int(support[0])
                print("size-12 example", mu, lam, k, "support endpoints",
                      d, int(support[-1]), "onset", row[d:d+5].tolist(),
                      "sum", sum(row), flush=True)

    def test_diff(arr, region, orders):
        counts["differences"] += arr.size
        bad = arr < 0
        if np.any(bad):
            counts["negative_differences"] += int(np.count_nonzero(bad))
            if "first_inconclusive" not in counts:
                idx = tuple(map(int, np.argwhere(bad)[0]))
                counts["first_inconclusive"] = (
                    mu, lams[idx[0]], region, orders, idx[1:], arr[idx])

    # d=j*k+r, 0<=r<=B: polynomial in k-B-1 for each fixed j,r.
    S = np.stack([samples[B+1+h][:, :, :B+1] for h in range(n)])
    for h in range(n):
        test_diff(S[0], "r<=B", h)
        if h+1 < n:
            S = S[1:] - S[:-1]

    # r>B: u=k-r-1, v=r-B-1. Only nodes u+v<=n-1 are needed.
    S = np.zeros((n, n, m, T+1), dtype=object)
    for u in range(n):
        for v in range(n-u):
            S[u, v] = samples[B+2+u+v][:, :, B+1+v]
    for h in range(n):
        line = S[0, :n-h]
        for b in range(n-h):
            test_diff(line[0], "r>B", (h,b))
            if b+1 < n-h:
                line = line[1:] - line[:-1]
        if h+1 < n:
            S = S[1:, :-1] - S[:-1, :-1]

def run(n):
    ps = sorted(parts(n, n))
    m = len(ps)
    cs = list(map(cells, ps))
    bounds = [(sum(a for a,l in c), sum(l for a,l in c)) for c in cs]
    X = np.array([[chi(lam, rho) for rho in ps] for lam in ps], dtype=np.int64)
    z = [math.prod(r**rho.count(r)*math.factorial(rho.count(r)) for r in set(rho))
         for rho in ps]
    fact = math.factorial(n)
    assert np.array_equal((X * np.array([fact//v for v in z])) @ X.T,
                          fact*np.eye(m, dtype=np.int64))
    threshold = 2**(n+1)*fact**2
    primes = []
    while math.prod(primes) <= threshold:
        primes.append(int(nextprime(13_000_000 + 1000*len(primes))))
    residues = []
    for p in primes:
        residues.append(reconstruct_mod(n, ps, cs, bounds, X, z, p))
        if n == 12:
            print("size 12 finished interpolation modulo", p,
                  "elapsed", round(time.monotonic()-start,1), flush=True)
    stats = dict(pairs=0, finite_polys=0, zero_polys=0, finite_coeffs=0,
                 positive_coeffs=0, differences=0, negative_differences=0, max_abs_b=0)
    numerators = []
    for j, (B,T) in enumerate(bounds):
        F = signed_crt([R[j] for R in residues], primes)
        peak = int(np.max(np.abs(F)))
        assert peak <= threshold//2
        stats["max_abs_b"] = max(stats["max_abs_b"], peak)
        assert np.array_equal(F, (-1)**n * F[::-1, ::-1])
        diag = np.zeros((B+1,T+1), dtype=np.int64)
        diag[0,0] = 1
        for a,l in cs[j]:
            diag[a:, l:] -= diag[:B+1-a, :T+1-l].copy()
        assert np.array_equal(F[:, :, j], diag)
        for i in range(j+1):
            if not dominates(ps[j], ps[i]):
                assert not np.any(F[:,:,i])
        numerators.append(F)
    assert stats["max_abs_b"] < 2**63
    np.savez_compressed(work / f"F{n}.npz",
                        **{"_".join(map(str,mu)): F.astype(np.int64)
                           for mu,F in zip(ps,numerators)})
    for j, (mu, F) in enumerate(zip(ps, numerators)):
        keep = [i for i in range(j+1) if dominates(mu, ps[i])]
        stats["pairs"] += len(keep)
        check_shape(n, mu, [ps[i] for i in keep], F[:,:,keep], stats)
    print("n", n, "shapes", m, "triangular zeros", m*m-stats["pairs"],
          "CRT primes", primes, "M", math.prod(primes), "threshold", threshold,
          stats, "elapsed", round(time.monotonic()-start,1), flush=True)

for n in (*range(1, 9), 12):
    run(n)
```
