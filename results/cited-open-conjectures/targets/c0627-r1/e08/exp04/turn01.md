```python
import numpy as np

P = np.array([[int(i in edge) for i in range(5)] for edge in
              [(0,1),(1,2),(2,3),(3,4),(4,0),(0,1,2),(1,2,3),(2,3,4)]],
             dtype=np.int16)

def digits(n, base, width):
    return ((n[:, None] // (base ** np.arange(width-1, -1, -1))) % base).astype(np.int16)

def complete(a, modulus, length):
    x = (-a @ P) % modulus
    o = length - a.sum(axis=1) - x.sum(axis=1)
    return o, x

# Even multiplicities: divide all counts by two, including the forced counts.
C = digits(np.arange(4**8), 4, 8)
o, x = complete(C, 4, 28)
valid = (0 <= o) & (o < 4)
F = valid.reshape(256, 256).astype(np.int32)
D = digits(np.arange(256), 4, 4)
R = (D @ D.T) % 4
M = [(R == s).astype(np.int32) for s in range(4)]
# Each matrix entry counts feasible c with c.b=0 mod 4, splitting after digit four.
cover = sum((M[s] @ F) @ M[-s % 4].T for s in range(4)).ravel()
i = int(cover.argmin())
b = C[i]
print("even profiles:", int(valid.sum()), "low-height classes:", len(cover),
      "uncovered:", int((cover == 0).sum()), "min/max:", int(cover.min()), int(cover.max()),
      "minimizers:", int((cover == cover.min()).sum()), "first minimizer:", b.tolist())
assert int(cover[0]) == int(valid.sum())
assert int(cover[i]) == np.count_nonzero(valid & ((C @ b) % 4 == 0))

# Look for a short certificate: six directions that cover every pair of scalars mod 4.
coef = np.array([(1,0),(0,1),(1,1),(1,-1),(1,2),(2,1)], dtype=np.int16)
assert all(any((j*s+k*t) % 4 == 0 for j,k in coef) for s in range(4) for t in range(4))
pool = C[valid]
place = 4 ** np.arange(7, -1, -1)
rng = np.random.default_rng(7168)
for batch in range(32):
    u, v = pool[rng.integers(len(pool), size=(2, 16384))]
    good = np.any(((u-v) & 1) != 0, axis=1)
    for j,k in coef[2:]:
        z = j*u + k*v
        good &= valid[(z % 4) @ place] | valid[((-z) % 4) @ place]
    hit = np.flatnonzero(good)
    if hit.size:
        u, v = u[hit[0]], v[hit[0]]
        print("six-direction certificate generators:", u.tolist(), v.tolist())
        for j,k in coef:
            z = j*u + k*v
            sign = 1 if valid[(z % 4) @ place] else -1
            c = ((sign*z) % 4)[None, :]
            oc, xc = complete(c, 4, 28)
            y = np.r_[oc, xc[0], c[0]]
            assert min(y) >= 0 and max(y) <= 3 and sum(y) == 28
            assert np.all((xc + c @ P) % 4 == 0)
            print("coefficients", (int(sign*j), int(sign*k)),
                  "actual counts [origin,singletons,edges,triples]:", (2*y).tolist())
        break
else:
    print("No six-direction subcertificate found in sampled pairs.")

# Exhaust all unrestricted a; compute an exact indexed coefficient for one lift
# of the hardest low-height class. Binomial weights are products of 7, 3 and 5.
h = b + 4*np.array([0,1,0,1,1,0,1,0], dtype=np.int16)
code = np.array([0,1,17,257,257,17,1,0], dtype=np.int16)
hist = np.zeros(4096, dtype=np.int64)
proj56 = proj8 = 0
for start in range(0, 8**8, 65536):
    A = digits(np.arange(start, start+65536), 8, 8)
    O, X = complete(A, 8, 56)
    ok = (0 <= O) & (O <= 7)
    proj56 += int(ok.sum())
    proj8 += int(np.count_nonzero((O >= 48) & (O <= 55)))
    keep = ok & ((A @ h) % 8 == 0)
    z = code[O[keep]] + code[A[keep]].sum(axis=1) + code[X[keep]].sum(axis=1)
    hist += np.bincount(z, minlength=4096)
N = sum(int(hist[t]) * 7**(int(t)&15) * 3**((int(t)>>4)&15) * 5**(int(t)>>8)
        for t in np.flatnonzero(hist))
print("all 8^8 count vectors checked; projected profiles of lengths 8,56:", proj8, proj56)
print("example h:", h.tolist(), "zero-sum multiplicity profiles:", int(hist.sum()),
      "exact indexed N56:", N)
```
