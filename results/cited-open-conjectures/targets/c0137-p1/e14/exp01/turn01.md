```python
import os
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"

from bisect import bisect_left
from collections import Counter
from functools import cache
from hashlib import sha256
from importlib.util import find_spec
from math import prod
import numpy as np

N = 18120
phi = list(range(N + 1))
primes = [[] for _ in phi]
for p in range(2, N + 1):
    if not primes[p]:
        for t in range(p, N + 1, p):
            primes[t].append(p)
            phi[t] -= phi[t] // p
indices = sorted((t for t in range(2, N + 1) if phi[t] < 3020),
                 key=lambda t: (phi[t], t))
h = [0, 0] + [1 << (len(primes[t]) - 1) for t in range(2, N + 1)]

def mobius_series(t, degree, inverse=False):
    terms = [(t, -1 if inverse else 1)]
    for p in primes[t]:
        terms += [(k // p, -e) for k, e in terms]
    a = [1] + [0] * degree
    for k, e in terms:
        if k > degree:
            continue
        if e == 1:
            for j in range(degree, k - 1, -1):
                a[j] -= a[j-k]
        else:
            for j in range(k, degree + 1):
                a[j] += a[j-k]
    return a

@cache
def odd_inverse_norm(r):
    # Degree < r: these are all coefficients of (1-x^r)/Phi_r.
    return sum(map(abs, mobius_series(r, r - phi[r], inverse=True)))

def inverse_norm(t):
    r = prod(p for p in primes[t] if p != 2)
    if r == 1:
        return 2 if t == 2 else 1
    # Phi_t is Phi_r(+/- x^u). Substitute in (1-x^r)/Phi_r.
    return odd_inverse_norm(r)

# Additional necessary bound, independent of coefficient height:
# Phi_t divides 1 +/- x^k with k>=2 and cofactor of l1-norm H[t].
# At each folded root this gives |Phi_t(w)| >= (1-rho^2)/H[t].
# The conjugate-pair product bound thus gives
# M^(phi(t)-14) <= 2^48 (c H[t])^8, i.e. 2^(phi(t)-134) <= (c H[t])^20.
# For t=2 use 1-x^2, not 1+x.
H = {t: inverse_norm(t) for t in indices}

def basic(t, c):
    return (1 << max(0, phi[t] - 174*h[t])) <= c**20

def strong(t, c):
    return basic(t, c) and (1 << max(0, phi[t] - 134)) <= (c*H[t])**20

def exceptional(t):
    for p in primes[t]:
        u = t
        while u % p == 0:
            u //= p
            if u > 1 and phi[u] < phi[t]:
                yield u, p

def pair_census(test, materialize=False):
    unit = {t for t in indices if test(t, 1)}
    ordinary = [t for t in indices if t in unit]
    ds = [phi[t] for t in ordinary]
    count = extra = 0
    pairs = []
    for t in indices:
        if phi[t] <= 8:  # A monic octic of constant 1 cannot be this entire sum.
            continue
        if t in unit:
            stop = bisect_left(ds, phi[t])
            count += stop
            if materialize:
                pairs.extend((t, u) for u in ordinary[:stop])
        for u, p in exceptional(t):
            if (t not in unit or u not in unit) and test(t, p) and test(u, p):
                extra += 1
                if materialize:
                    pairs.append((t, u))
    return count, extra, pairs

raw = Counter(phi[t] for t in indices)
raw_pairs = sum(k * sum(v for d, v in raw.items() if d < D)
                for D, k in raw.items() if D > 8)
b, e, _ = pair_census(basic)
a, f, pairs = pair_census(strong, True)
assert len(pairs) == len(set(pairs)) == a + f
active = sorted({t for pair in pairs for t in pair})
ix = {t: j for j, t in enumerate(active)}
ij = np.array([(ix[t], ix[u]) for t, u in pairs], dtype=np.int32)
Dmax = max(phi[t] for t in active)
C = np.zeros((len(active), Dmax+1), dtype=np.int32)
for j, t in enumerate(active):
    v = mobius_series(t, phi[t])
    assert v == v[::-1] and v[0] == 1
    C[j, :len(v)] = v

print("indices, unequal pairs with D>8, basic survivors, strengthened survivors:",
      len(indices), raw_pairs, b+e, a+f, flush=True)
print("new exceptional pairs at each cutoff:", e, f,
      "active indices:", len(active), "maximum D:", Dmax, flush=True)
print("python-flint available:", find_spec("flint") is not None, flush=True)

def sieve(p, ij):
    # Encode residues of degree <8 in base p. Do not require the octic
    # modulus to be irreducible, squarefree, or coprime to its reciprocal.
    radix = p**np.arange(8, dtype=np.int64)
    words = np.arange(p**8, dtype=np.int64)[:, None]
    digits = words // radix % p
    neg = ((-digits % p) @ radix).astype(np.uint16)
    mods = digits[digits[:, 0] == 1]
    assert len(mods) == p**7
    left, right = ij.T
    keep = np.zeros(len(ij), dtype=bool)
    cf = C.astype(np.float64)
    # BLAS sums are exact integers: bound every partial sum, not just
    # the final residue. All entries in each power table are in [0,p).
    assert (p-1)*int(np.abs(C).sum(axis=1).max()) < 2**52
    for start in range(0, len(mods), 32):
        m = mods[start:start+32]
        k = len(m)
        powers = np.empty((Dmax+1, k, 8), dtype=np.int16)
        powers[0] = 0
        powers[0, :, 0] = 1
        for d in range(1, Dmax+1):
            old = powers[d-1]
            new = -old[:, 7:8] * m
            new[:, 1:] += old[:, :-1]
            powers[d] = new % p
        w = (cf @ powers.reshape(Dmax+1, 8*k).astype(np.float64))
        w = w.astype(np.int64).reshape(len(active), k, 8)
        r = ((w % p) @ radix).astype(np.uint16)
        s = neg[r]
        for j in range(0, len(ij), 16384):
            sl = slice(j, j+16384)
            keep[sl] |= np.any(r[left[sl]] == s[right[sl]], axis=1)
    return ij[keep]

for p in (2, 3):
    ij = sieve(p, ij)
    print("after all monic constant-1 octics mod", p, ":", len(ij), flush=True)

surv = sorted((active[i], active[j]) for i, j in ij)
print("survivor SHA256, ASCII 'higher-index-by-totient,other\\n':",
      sha256("".join(f"{t},{u}\n" for t,u in surv).encode()).hexdigest())
print("survivors by floor(D/50):", sorted(Counter(phi[t]//50 for t,u in surv).items()))
print("first ten survivors:", surv[:10])
```
