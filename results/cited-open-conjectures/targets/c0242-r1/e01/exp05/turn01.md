```python
from math import comb, isqrt
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import primerange, isprime

M = 10_000_019
LIMIT = 24_576
assert isprime(M) and LIMIT + 3 < M
start = monotonic()

fac = [1] * (LIMIT + 4)
inv = fac.copy()
for j in range(1, len(fac)):
    fac[j] = fac[j-1] * j % M
inv[-1] = pow(fac[-1], -1, M)
for j in range(len(inv)-1, 0, -1):
    inv[j-1] = inv[j] * j % M
inv = np.array(inv, dtype=np.int64)

def signed_row(d):
    b = (inv[:d+1] * inv[d::-1] % M) * fac[d] % M
    b[1::2] *= -1
    return b

def cyclic(b, s, L):
    folded = np.pad(b, (0, (-len(b)) % L)).reshape(-1, L).sum(axis=0)
    return (np.roll(folded, -s) % M).astype(np.int32)

@lru_cache(None)
def pairs(m):
    return tuple(x.astype(np.uint16) for x in np.triu_indices(m, 1))

def integer_difference(n, L, A, j):
    d, h = n - 2*j, n//2
    residues = {r % L for a in A for r in (a, -a)}
    total, b = 0, 1
    for i in range(d+1):
        if (j+i-h) % L in residues:
            total += -b if i & 1 else b
        b = b * (d-i) // (i+1)
    return total

present = np.zeros(M, dtype=np.bool_)

def search(p):
    n, h = p+3, (p+3)//2
    low = signed_row(n-2)
    periods = profiles = first_hits = joint_hits = 0
    Lmin = (isqrt(4*n-1)+1) | 1
    for L in range(Lmin, isqrt(16*n)+1, 2):
        m = L//2
        v = cyclic(low, h-1, L)
        y = v[1:m+1]
        x = (v[:m] + v[2:m+2] - 2*y) % M
        if L == Lmin:
            assert np.array_equal(x, cyclic(signed_row(n), h, L)[1:m+1])
        periods += 1
        profiles += comb(m, 4)
        I, J = pairs(m)
        u = (x[I] + x[J]) % M
        opp = np.where(u == 0, 0, M-u)
        present[u] = True
        good = np.flatnonzero(present[opp])
        present[u] = False
        if not len(good):
            continue
        order = good[np.argsort(u[good])]
        keys = u[order]
        targets = opp[good]
        left = keys.searchsorted(targets)
        right = keys.searchsorted(targets, side="right")
        for t, lo, hi in zip(good, left, right):
            for e in order[lo:hi]:
                if J[t] >= I[e]:
                    continue
                # Every four-set has exactly one split a<b<c<d.
                first_hits += 1
                ids = (I[t], J[t], I[e], J[e])
                if sum(int(y[i]) for i in ids) % M:
                    continue
                joint_hits += 1
                A = tuple(int(i)+1 for i in ids)
                D0, D2 = (integer_difference(n, L, A, j) for j in (0, 1))
                assert D0 % (2*M) == D2 % (2*M) == 0
                print("joint", p, L, A, "integer zeros", D0 == 0, D2 == 0,
                      flush=True)
                if D0 == D2 == 0:
                    D4 = integer_difference(n, L, A, 2)
                    print("CERTIFICATE", {"p": p, "n": n, "L": L, "A": A,
                          "sum_V": (0, 0), "centered_D_n_minus_4_hex": hex(D4)},
                          flush=True)
                    raise SystemExit
    return (1, periods, profiles, first_hits, joint_hits)

total = [0]*5
last = None
print("counts: primes, (p,L), four-sets, top-row zeros mod M, joint zeros mod M")
for lower in range(8192, LIMIT, 4096):
    band = [0]*5
    for p in primerange(lower+1, min(lower+4096, LIMIT)+1):
        if p % 30 != 1:
            continue
        result = search(p)
        band = [a+b for a,b in zip(band, result)]
        total = [a+b for a,b in zip(total, result)]
        last = p
        if monotonic()-start > 225:
            break
    print("band", lower, "through prime", last, band, flush=True)
    if monotonic()-start > 225:
        break
print("TOTAL", total, "last prime", last, "seconds", round(monotonic()-start, 2))
```
