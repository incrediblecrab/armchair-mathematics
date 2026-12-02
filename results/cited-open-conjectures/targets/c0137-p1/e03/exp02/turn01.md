```python
from collections import Counter
import numpy as np
import sympy as sp

x = sp.Symbol("x")
primes = list(sp.primerange(3, 100))

def trim(a):
    nz = np.flatnonzero(a)
    return a[:nz[-1] + 1] if nz.size else a[:0]

def rem(a, b, p):
    d = len(b) - 1
    assert d >= 0
    a = a.copy()
    inv = pow(int(b[-1]), -1, p)
    for i in range(len(a) - 1, d - 1, -1):
        q = int(a[i]) * inv % p
        if q:
            a[i-d:i+1] -= q * b
    return trim(a[:d] % p)

def gcd_mod(a, b, p):
    while len(b):
        a, b = b, rem(a, b, p)
    return a * pow(int(a[-1]), -1, p) % p

def test(k, C, p):
    N = 1 << k
    A = C.copy()
    A[0] += 1
    H = ((N - np.arange(len(C))) * A) % p
    assert H[-1] != 0
    r = np.array([0, 1], dtype=np.int64)
    for _ in range(k):
        if not len(r):
            break
        r = rem(np.convolve(r, r) % p, H, p)
    A[:len(r)] += r
    return gcd_mod(H, rem(A % p, H, p), p)

indices = []
for m in range(3, 1002, 2):
    f = sp.factorint(m)
    if len(f) >= 3 and all(e == 1 for e in f.values()):
        indices.append(m)
indices = [231] + [m for m in indices if m != 231]
Cs = {m: np.array(sp.cyclotomic_poly(m, x, polys=True).all_coeffs()[::-1],
                  dtype=np.int64) for m in indices}
print("admissible m before degree check:", len(indices), sorted(indices), flush=True)

survivors = []
total = Counter()
for k in range(9, 16):
    counts = Counter()
    witnesses = []
    skipped = []
    for m in indices:
        C = Cs[m]
        gap = (1 << k) - (len(C) - 1)
        if not gap:
            skipped.append(m)
            continue
        trials = []
        for p in primes:
            if gap % p == 0:
                continue
            g = test(k, C, p)
            trials.append((p, len(g) - 1))
            if len(g) == 1:
                assert g.tolist() == [1]
                counts[p] += 1
                witnesses.append((m, p))
                break
        else:
            survivors.append((k, m, trials))
        if (k, m) == (9, 231):
            S = sp.Poly(x**512 + 1 + sp.cyclotomic_poly(231, x), x,
                        modulus=trials[-1][0])
            direct = S.gcd(S.diff())
            assert direct.degree() == trials[-1][1]
            print("seed (1024,231): phi degree", len(C)-1,
                  "trials (prime,gcd degree)", trials,
                  "independent gcd(S,S')", direct.as_expr(), flush=True)
    total.update(counts)
    print("k", k, "unit witnesses (m,prime)", sorted(witnesses),
          "counts", dict(sorted(counts.items())), "equal-degree skips", skipped,
          flush=True)
print("certified squarefree", sum(total.values()), "by prime", dict(sorted(total.items())))
print("require rational gcd:", survivors)
```
