```python
import time
import numpy as np

start = time.monotonic()
N = 6**6
ts = range(1, 7)

def words(lo, hi, n):
    ids = np.arange(lo, hi, dtype=np.int32)
    w = np.empty((n, hi-lo), dtype=np.int16)
    for j in reversed(range(n)):
        w[j] = ids % 6 + 1
        ids //= 6
    return w

def inverse_product(w):
    inv = np.array([0, 1, 4, 5, 2, 3, 6], dtype=np.int16)
    return inv[w.prod(axis=0) % 7]

def codes(w, inv, t):
    x = np.ones_like(inv)
    y = np.zeros_like(inv)
    z, d = y.copy(), x.copy()
    for a, b in zip(w[::2], w[1::2]):
        y, d = (y + a*x) % 7, (d + a*z) % 7
        x, z = (x + t*b*y) % 7, (z + t*b*d) % 7
    return (((x*inv % 7)*7 + y*inv % 7)*7 + z*inv % 7)*7 + d*inv % 7

def derivative_parts(w):
    p = w[::2].cumsum(axis=0, dtype=np.int16)
    b = w[1::2]
    return p[-1] % 7, b.sum(axis=0) % 7, ((2*p-p[-1])*b).sum(axis=0) % 7

pre = np.vstack((np.ones((2, N), dtype=np.int16), words(0, N, 6)))
ip = inverse_product(pre)
pa, pb, pd = derivative_parts(pre)

# Transpose the bitset join: one bit per normalized prefix. All suffixes
# with the same normalized evaluation matrix use precisely the same mask.
ids = np.arange(7**4, dtype=np.int16)
digits = np.stack([(ids // 7**i) % 7 for i in (3, 2, 1, 0)], axis=1)
x, y, z, d = digits.T
valid = ids[np.isin((x*d-y*z) % 7, [1, 2, 4])]
coeff = digits[valid][:, [0, 2, 1, 3]] * np.array([1, 1, -1, -1], dtype=np.int16)
diag_diff = (coeff @ digits.T) % 7
tables = []
for t in ts:
    pc = codes(pre, ip, t).astype(np.intp)
    ok = diag_diff == pow(t, 8, 7)
    table = [None] * 7**4
    for j, v in enumerate(valid):
        packed = np.packbits(ok[j, pc], bitorder="little")
        table[v] = int.from_bytes(packed.tobytes(), "little")
    tables.append(table)

hist = np.zeros(7, dtype=np.int64)
examples = {}
for block in range(36):
    suf = words(block*N, (block+1)*N, 8)
    iv = inverse_product(suf)
    sa, sb, sd = derivative_parts(suf)
    masks = [map(table.__getitem__, codes(suf, iv, t).tolist())
             for t, table in zip(ts, tables)]
    pi, si = [], []
    for j, (m1, m2, m3, m4, m5, m6) in enumerate(zip(*masks)):
        m = m1 & m2 & m3 & m4 & m5 & m6
        while m:
            low = m & -m
            pi.append(low.bit_length()-1)
            si.append(j)
            m ^= low
    I, J = np.asarray(pi, dtype=np.intp), np.asarray(si, dtype=np.intp)
    lam = -(pd[I] + sd[J] + pa[I]*sb[J] - pb[I]*sa[J]) % 7
    hist += np.bincount(lam, minlength=7)
    for k in range(7):
        if k not in examples:
            hits = np.flatnonzero(lam == k)
            if hits.size:
                i = hits[0]
                examples[k] = pre[:, I[i]].tolist() + suf[:, J[i]].tolist()
    if block in (0, 11, 23, 35):
        print("blocks", block+1, "hist", hist.tolist(), "seconds",
              round(time.monotonic()-start, 1), flush=True)
        if block == 0:
            print("first zero-bin witness:", examples.get(0), flush=True)

def polynomial(h):
    x = np.zeros(9, dtype=np.int64)
    x[0] = 1
    d = x.copy()
    y, z = x*0, x*0
    u = 1
    for a, b in zip(h[::2], h[1::2]):
        y, d = (y+a*x) % 7, (d+a*z) % 7
        x[1:] = (x[1:]+b*y[:-1]) % 7
        z[1:] = (z[1:]+b*d[:-1]) % 7
        u = u*a*b % 7
    r = (x-d) % 7
    r[8] = (r[8]-u) % 7
    return u, r.tolist()

print("normalized halves", 6**14, "scalar survivors", int(hist.sum()),
      "lambda=0..6", hist.tolist())
for k, h in sorted(examples.items()):
    u, r = polynomial(h)
    assert r == [0, (-k) % 7, 0, 0, 0, 0, 0, k, 0], (k, h, r)
    if k in (0, 1):
        print("lambda", k, "half", h, "u", u, "R low-to-high", r)

if 0 in examples:
    h = examples[0]
    L, R = [0]*29, [0]*29
    vertices = []
    for j, step in enumerate(h + [-a for a in h]):
        v, fixed = (L, R) if j % 2 == 0 else (R, L)
        v[0] = (v[0]+step) % 7
        for i in range(2, 29):
            rhs = R[0]*L[i-2] if i % 4 in (2, 3) else L[0]*R[i-2]
            v[i] = (rhs-fixed[i]) % 7
            if j % 2 == 0 and i == 2:
                L[1] = L[2]
        vertices.append(tuple(v))
    residuals = []
    for j, v in enumerate(vertices):
        w = vertices[(j+1) % 32]
        l, r = (v, w) if j % 2 == 0 else (w, v)
        assert l[1] == l[2] and r[1] == 0
        for i in range(2, 29):
            rhs = r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]
            residuals.append((l[i]+r[i]-rhs) % 7)
    distinct = len({(j % 2, v) for j, v in enumerate(vertices)})
    bt = sum(v == vertices[(j-2) % 32] for j, v in enumerate(vertices))
    print("both endpoints zero:", not any(L+R), "distinct vertices:", distinct,
          "cyclic backtracks:", bt, "zero incidence residuals:",
          residuals.count(0), "/", len(residuals))
    assert not any(L+R) and distinct == 32 and bt == 0 and not any(residuals)
```
