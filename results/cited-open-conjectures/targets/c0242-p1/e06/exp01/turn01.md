```python
import math
import itertools
import numpy as np
from sympy import primerange

n = 8200
H = np.array([[a, 0, a] for a in range(3)], dtype=np.uint8)
primes = list(reversed(list(primerange(4101, 8200))))
print("largest gaps (upper prime, lower prime, gap):",
      sorted(((a, b, a-b) for a, b in zip(primes, primes[1:])),
             key=lambda x: -x[2])[:12])

def weights(t, p):
    b = 1
    w = []
    for k in range(t + 1):
        w.append((b, b * (t - 2*k)**2 % p))
        if k != t:
            b = -b * (t-k) * pow(k+1, -1, p) % p
    return np.array(w, dtype=np.int64)

def sums(w, p):
    a = np.zeros(1, dtype=np.int32)
    b = a.copy()
    for x, y in w.tolist():
        a = np.concatenate((a, (a+x) % p, (a+2*x) % p))
        b = np.concatenate((b, (b+y) % p, (b+2*y) % p))
    return a, b

def digits(codes, length):
    cols = []
    for _ in range(length):
        cols.append((codes % 3).astype(np.uint8))
        codes = codes // 3
    return np.stack(cols, axis=1) if cols else np.empty((len(codes), 0), np.uint8)

def extend(H, p, left):
    t = n-p
    old = H.shape[1]
    w = weights(t, p)
    right = t+1-old-left
    u, v = sums(w[old:old+left], p)
    key = u*p+v
    perm = np.argsort(key, kind="stable")
    key = key[perm]
    x, y = sums(w[old+left:], p)
    targets = (-H @ w[:old]) % p if H.dtype.kind == "i" else (-(H @ w[:old])) % p
    out = []
    batch = max(1, 150000 // len(x))
    for start in range(0, len(H), batch):
        z = targets[start:start+batch]
        q = (((z[:, 0:1]-x) % p)*p + (z[:, 1:2]-y) % p).ravel()
        i = np.searchsorted(key, q)
        hits = np.flatnonzero(key[np.minimum(i, len(key)-1)] == q)
        if not len(hits):
            continue
        lo = i[hits]
        multiplicity = np.searchsorted(key, q[hits], side="right") - lo
        rr = np.repeat(hits, multiplicity)
        offsets = np.arange(len(rr)) - np.repeat(np.cumsum(multiplicity)-multiplicity, multiplicity)
        lc = perm[np.repeat(lo, multiplicity)+offsets]
        out.append(np.column_stack((H[start+rr//len(x)], digits(lc, left),
                                    digits(rr % len(x), right))))
    return np.concatenate(out) if out else np.empty((0,t+1), dtype=np.uint8)

def describe(row):
    return [(v, sum(1 for _ in group)) for v, group in itertools.groupby(row.tolist())]

last_small = None
peak = (0, None)
for p in primes:
    g = n-p+1-H.shape[1]
    left = min(13, g, max(0, round((g+math.log(max(1, len(H)),3))/2)))
    queries = len(H)*3**(g-left)
    estimated_hits = len(H)*3**g / p**2
    if queries > 18_000_000 or estimated_hits * (n-p+1) > 90_000_000:
        print("stopping BEFORE prime", p, "gap", g, "prefixes", len(H),
              "table", 3**left, "queries", queries, flush=True)
        break
    H = extend(H, int(p), left)
    if p == 8191:
        w = weights(9, p)
        brute = [r for a in range(3) for tail in itertools.product(range(3), repeat=7)
                 if not np.any((np.array(r := (a,0,a)+tail) @ w) % p)]
        assert set(map(tuple, H.tolist())) == set(brute)
    if len(H) > peak[0]:
        peak = (len(H), p)
    if len(H) <= 8:
        last_small = (p, [describe(row) for row in H])
    if p >= 8081 or g >= 18 or len(H) >= 100 or p == primes[-1]:
        print("p,t,g,H:", p, n-p, g, len(H), flush=True)
    if not len(H):
        break
print("peak:", peak, "last small frontier (prime, run-length encoded rows):", last_small)
print("last completed prefix length and count:", H.shape[1], len(H))
```
