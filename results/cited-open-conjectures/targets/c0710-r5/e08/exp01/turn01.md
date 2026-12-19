```python
from math import gcd, isqrt
import numpy as np

I, J = np.array([
    (i, j) for i in range(-56, 57) for j in range(-56, 57)
    if i and j and i != j and max(0, i, j) - min(0, i, j) <= 56
], dtype=np.int64).T

# P <= 56*l and l = k+d <= k*d+1 <= 897.
limit = 56 * 897
rho = np.ones(limit + 1, dtype=np.int64)
prime = bytearray(b"\x01") * (limit + 1)
for p in range(2, limit + 1):
    if prime[p]:
        prime[2*p::p] = bytes(limit//p - 1)
        if p != 2:
            rho[p::p] *= 2
rho[4::4] *= 2
rho[8::8] *= 2

offsets = np.arange(-56, 57, dtype=np.int64)
columns = np.arange(57)
hist = np.zeros(58, dtype=np.int64)
gap_pairs = eligible = integral = primitive = window_total = 0
best = -1
witness = None

def exact_hits(a, q):
    return [(n, isqrt(z)) for n in range(57)
            if (z := a + n*q) >= 0 and isqrt(z)**2 == z]

for k in range(1, 897):
    for d in range(1, 896//k + 1):
        gap_pairs += 1
        l = k + d
        D = k*l*d
        n = k*J - l*I
        ok = 16*n >= D  # Positive ratio and C <= 16P.
        if not ok.any():
            continue
        i, j, n = I[ok], J[ok], n[ok]
        g = np.gcd(n, D)
        P, C = n//g, D//g
        q = P*C
        ok = (q > 10**6) & (rho[P] <= 8)
        eligible += int(ok.sum())
        i, j, P, C, q = (v[ok] for v in (i, j, P, C, q))
        num = C*i - k*k*P
        ok = num % (2*k) == 0
        integral += int(ok.sum())
        y = num[ok]//(2*k)
        i, j, P, C, q = (v[ok] for v in (i, j, P, C, q))
        ok = np.gcd(y, q) == 1
        i, j, P, C, q, y = (v[ok] for v in (i, j, P, C, q, y))
        primitive += len(y)
        assert np.all((y+k*P)**2 == y*y + i*q)
        assert np.all((y+l*P)**2 == y*y + j*q)

        lo = np.minimum(0, np.minimum(i, j))
        span = np.maximum(0, np.maximum(i, j)) - lo
        A = y*y + lo*q  # Earliest of the three square terms.
        window_total += int((57-span).sum())
        for b in range(0, len(y), 512):
            sl = slice(b, b+512)
            z = A[sl, None] + q[sl, None]*offsets
            z0 = np.maximum(z, 0)
            # Float only proposes the root; exact integer bracketing certifies it.
            r = np.sqrt(z0).astype(np.int64)
            rr = r*r
            assert np.all(rr <= z0) and np.all(z0 < (r+1)**2)
            cs = np.cumsum(rr == z, axis=1, dtype=np.int16)
            counts = cs[:, 56:].copy()
            counts[:, 1:] -= cs[:, :56]
            valid = columns >= span[sl, None]
            h = np.bincount(counts[valid], minlength=58)
            hist += h
            top = int(np.flatnonzero(h)[-1])
            if top > best:
                row, col = np.argwhere(valid & (counts == top))[0]
                t = b + int(row)
                step = int(q[t])
                a = int(A[t]) + (int(col)-56)*step
                hits = exact_hits(a, step)
                assert len(hits) == top and gcd(a, step) == 1
                best = top
                witness = dict(a=a, q=step, P=int(P[t]), C=int(C[t]),
                               y=int(y[t]), k=k, l=l, i=int(i[t]),
                               j=int(j[t]), hits=hits)

assert int(hist.sum()) == window_total and not hist[:3].any()
print("benchmark (index, root):", exact_hits(1, 24))
print("ordered gap pairs:", gap_pairs, "signed offset pairs per gap pair:", len(I))
print("eligible tuples:", eligible, "integral:", integral, "primitive:", primitive)
print("containing-window incidences by exact hit count:",
      {h: int(v) for h, v in enumerate(hist) if v}, "total:", window_total)
print("maximum:", best, "rebuildable witness:", witness)
```
