```python
import os
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"

import math
import time
from pathlib import Path
from collections import Counter
from functools import cache
from itertools import accumulate
import numpy as np

start = time.monotonic()
mu = (6, 5, 4, 3, 2, 1)
n, A, B, m = 21, 35, 56, 20
path = Path("stair6_gram_380372mf.npz")

def rebuild():
    def parts(v, cap):
        if not v:
            yield ()
        for j in range(min(v, cap), 0, -1):
            for tail in parts(v-j, j):
                yield (j,) + tail

    rho = list(parts(n, n))
    lam = [v for v in rho if all(a <= b for a, b in zip(accumulate(v), accumulate(mu)))]
    L, R = len(lam), len(rho)
    assert (L, R, lam[0]) == (288, 792, mu)

    @cache
    def hooks(v, r):
        l = len(v)
        beta = {x+l-1-i for i, x in enumerate(v)}
        out = []
        for b in beta:
            c = b-r
            if c >= 0 and c not in beta:
                moved = sorted(beta-{b} | {c}, reverse=True)
                w = tuple(x-l+1+i for i, x in enumerate(moved))
                out.append((tuple(x for x in w if x), (-1)**sum(c < x < b for x in beta)))
        return out

    @cache
    def char(v, u):
        if not u:
            return int(not v)
        return sum(s*char(w, u[1:]) for w, s in hooks(v, u[0]))

    C = np.array([[char(v, u) for u in rho] for v in lam], dtype=np.int64)
    char.cache_clear()
    hooks.cache_clear()
    z = [math.prod(r**v * math.factorial(v) for r, v in Counter(u).items()) for u in rho]
    w = np.zeros((n+1, R), dtype=np.int64)
    w[0] = 1
    for i, u in enumerate(rho):
        for r in u:
            w[r:, i] -= w[:-r, i].copy()
    K = np.zeros((A+1, B+1), dtype=np.int64)
    K[0, 0] = 1
    for a in range(6):
        for _ in range(6-a):
            K[a:, a+1:] -= K[:A+1-a, :B-a].copy()

    def solve(p):
        invz = np.array([pow(v, -1, p) for v in z], dtype=np.int64)
        proj = np.ascontiguousarray(((C % p)*invz % p).T, dtype=np.float64)
        chars = np.ascontiguousarray(C % p, dtype=np.float64)
        assert R*(p-1)**2 < 2**53
        x = np.zeros((A+1, B//2+1, R), dtype=np.int64)
        y = np.zeros_like(x)
        out = np.zeros((*x.shape[:2], L), dtype=np.int64)
        for diag in range(A+B//2+1):
            a = np.arange(max(0, diag-B//2), min(A, diag)+1)
            b = diag-a
            delta = np.zeros((len(a), R), dtype=np.int64)
            for j in range(1, min(n, diag)+1):
                u = b >= j
                delta[u] += y[a[u], b[u]-j]*w[j]
                u = a >= j
                delta[u] -= x[a[u]-j, b[u]]*w[j]
            delta %= p
            sch = (delta.astype(np.float64) @ proj).astype(np.int64) % p
            sch[:, 0] = K[a, b] % p
            out[a, b] = sch
            x[a, b] = (sch.astype(np.float64) @ chars).astype(np.int64) % p
            y[a, b] = (x[a, b]-delta) % p
        return out

    p, q = 1000003, 1000033
    u, v = solve(p), solve(q)
    half = u + p*((v-u)*pow(p, -1, q) % q)
    half = np.where(half > p*q//2, half-p*q, half)
    # The preceding run certified uniqueness of this centered lift.
    assert np.array_equal(half[:, 28], -half[::-1, 28])
    N = np.concatenate((half, -half[::-1, -2::-1]), axis=1)
    assert np.array_equal(N[:, :, 0], K)
    return N, lam

if path.is_file():
    with np.load(path, allow_pickle=False) as data:
        N = data["N"]
        lam = [tuple(int(x) for x in row if x) for row in data["labels"]]
else:
    N, lam = rebuild()

assert N.shape == (36, 57, 288) and lam[0] == mu
assert np.max(np.abs(N)) == 31937415
assert np.count_nonzero(N[:, :29]) == 182127
assert np.array_equal(N, -N[::-1, ::-1])
print("certified numerator ready", flush=True)

hs = np.arange(3, 29)
mixed_orders = [(i, j) for j in range(m+1) for i in range(m+1-j)]
stats, examples = {}, {}
sweep = np.zeros(3, dtype=np.int64)

def record(kind, h, arr, decode, lo):
    assert arr.ndim == 2 and arr.size
    key = kind, h
    nz = int(np.count_nonzero(arr))
    neg = int(np.count_nonzero(arr < 0))
    mn = int(arr.min())
    pos, zero, negatives, oldmin = stats.get(key, (0, 0, 0, mn))
    stats[key] = (pos+nz-neg, zero+arr.size-nz, negatives+neg, min(mn, oldmin))
    if neg and key not in examples:
        row, target = map(int, np.argwhere(arr < 0)[0])
        examples[key] = (decode(row), lam[lo+target], int(arr[row, target]))

# For each requested grid point specialize first, then divide by (1-q)^21
# via 21 prefix sums. This evaluates all bands at once with Python integers.
for lo in range(0, len(lam), 24):
    hi = min(lo+24, len(lam))
    T = hi-lo
    grid = np.empty((26, A+m+1, A+m+1, T), dtype=object)
    for k in range(8, 2*A+m+1):
        end = 28*k+7
        v = np.zeros((end+1, T), dtype=object, order="F")
        for j in range(min(B, end//k)+1):
            take = min(A+1, end-j*k+1)
            v[j*k:j*k+take] += N[:take, j, lo:hi]
        for _ in range(n):
            np.cumsum(v, axis=0, out=v)

        neg = int(np.count_nonzero(v < 0))
        nz = int(np.count_nonzero(v))
        sweep += (nz-neg, v.size-nz, neg)
        if neg and "actual" not in examples:
            d, target = map(int, np.argwhere(v < 0)[0])
            examples["actual"] = (lam[lo+target], k, d, int(v[d, target]))

        r = np.arange(max(0, k-1-A-m), min(k-1, A+m)+1)
        s = k-1-r
        use = (r < A) | (s <= m)
        r, s = r[use], s[use]
        grid[:-1, r, s, :] = v[hs[:-1, None]*k + r]
        use = r <= 7
        grid[-1, r[use], s[use], :] = v[28*k+r[use]]

    for idx, h0 in enumerate(hs):
        h = int(h0)
        nr = 8 if h == 28 else A
        rr, ss = np.indices((nr, A))
        rr, ss = rr[rr+ss+1 >= 8], ss[rr+ss+1 >= 8]
        record("square", h, grid[idx, rr, ss, :],
               lambda u: (int(rr[u]), int(ss[u])), lo)

        tab = grid[idx, :nr, A:A+m+1, :]
        strip = np.empty((nr, m+1, T), dtype=object)
        for j in range(m+1):
            strip[:, j] = tab[:, 0]
            if j < m:
                tab = np.diff(tab, axis=1)
        record("strip", h, strip.reshape(-1, T),
               lambda u: ("r,s,order_s", u//(m+1), A, u%(m+1)), lo)

        if h < 28:
            tab = grid[idx, A:A+m+1, :m+1, :]
            mixed = np.empty((len(mixed_orders), T), dtype=object)
            row = 0
            for j in range(m+1):
                ray = tab[:m+1-j, 0, :]
                for i in range(m+1-j):
                    mixed[row] = ray[0]
                    row += 1
                    if i < m-j:
                        ray = np.diff(ray, axis=0)
                if j < m:
                    tab = np.diff(tab, axis=1)
            assert row == len(mixed_orders)
            record("mixed", h, mixed, lambda u: ("orders_r_s", mixed_orders[u]), lo)
    del grid
    print("targets completed:", hi, "seconds:", round(time.monotonic()-start, 1), flush=True)

print("direct k=8..90, all lower-half degrees (+,0,-):", sweep.tolist())
for kind in ("square", "strip", "mixed"):
    rows = [v for (name, h), v in stats.items() if name == kind]
    print(kind, "(+,0,-), minimum:",
          tuple(sum(v[i] for v in rows) for i in range(3)), min(v[3] for v in rows))
print("band : square zeros, strip minimum, mixed minimum")
for h in range(3, 29):
    print(h, stats["square", h][1], stats["strip", h][3],
          stats["mixed", h][3] if h < 28 else "not needed")
print("negative actuals or difference examples (not independently confirmed):", examples)
```
