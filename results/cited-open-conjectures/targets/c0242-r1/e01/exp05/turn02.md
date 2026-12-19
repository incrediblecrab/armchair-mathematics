```python
from math import comb, isqrt
from time import monotonic
import numpy as np
from sympy import primerange

P, Q = 10_000_019, 1_000_000_007
LIMIT = 100_000
start = monotonic()

def factorial_tables(mod):
    f = [1] * (LIMIT + 4)
    for k in range(1, len(f)):
        f[k] = f[k-1] * k % mod
    g = [1] * len(f)
    g[-1] = pow(f[-1], -1, mod)
    for k in range(len(f)-1, 0, -1):
        g[k-1] = g[k] * k % mod
    return f, np.array(g, dtype=np.int64)

fp, gp = factorial_tables(P)
fq, gq = factorial_tables(Q)

def row(d, f, g, mod):
    b = ((g[:d+1] * g[d::-1]) % mod) * f[d] % mod
    b[1::2] *= -1
    return b

def fold(b, s, L, mod):
    t = len(b) // L * L
    v = b[:t].reshape(-1, L).sum(axis=0)
    v[:len(b)-t] += b[t:]
    return np.roll(v % mod, -s).astype(np.int32)

def difference(n, L, A, j):
    d = n - 2*j
    R = {a % L for x in A for a in (x, -x)}
    b, D = 1, 0
    for i in range(d+1):
        if (i - d//2) % L in R:
            D += -b if i & 1 else b
        b = b * (d-i) // (i+1)
    return D

max_m = isqrt(16*(LIMIT+3))//2
J, I = (v.astype(np.int32) for v in np.tril_indices(max_m, -1))
present = np.zeros(P, dtype=np.bool_)

def search(p):
    n, h = p+3, (p+3)//2
    low = row(n-2, fp, gp, P)
    highQ = row(n, fq, gq, Q)
    counts = [1, 0, 0, 0, 0, 0, 0, 0]
    for L in range((isqrt(4*n-1)+1) | 1, isqrt(16*n)+1, 2):
        m = L//2
        counts[1] += 1
        counts[2] += comb(m, 4)
        v = fold(low, h-1, L, P)
        y = v[1:m+1]
        x = (v[:m] + v[2:m+2] - 2*y) % P
        k = m*(m-1)//2
        i, j = I[:k], J[:k]
        u = (x[i] + x[j]) % P
        opp = np.where(u == 0, 0, P-u)
        present[u] = True
        t = np.flatnonzero(present[opp])
        present[u] = False
        if not len(t):
            continue
        order = t[np.argsort(u[t])]
        keys, targets = u[order], opp[t]
        lo = keys.searchsorted(targets)
        lengths = keys.searchsorted(targets, side="right") - lo
        if np.all(lengths == 1):
            e = order[lo]
        else:
            ends = np.cumsum(lengths)
            e = order[np.arange(ends[-1]) + np.repeat(lo - ends + lengths, lengths)]
            t = np.repeat(t, lengths)
        keep = j[t] < i[e]
        t, e = t[keep], e[keep]
        if not len(t):
            continue
        a, b, c, d = i[t], j[t], i[e], j[e]
        counts[3] += len(t)
        joint = (y[a] + y[b] + y[c] + y[d]) % P == 0
        z = fold(highQ, h, L, Q)[1:m+1].astype(np.int64)
        topPQ = (z[a] + z[b] + z[c] + z[d]) % Q == 0
        counts[4] += int(joint.sum())
        counts[5] += int(topPQ.sum())
        for s in np.flatnonzero(joint | topPQ):
            A = tuple(int(col[s])+1 for col in (a, b, c, d))
            D0, D2 = (difference(n, L, A, j0) for j0 in (0, 1))
            assert D0 % (2*P) == 0
            assert bool(joint[s]) == (D2 % (2*P) == 0)
            assert bool(topPQ[s]) == (D0 % (2*Q) == 0)
            counts[6] += int(D0 == 0)
            counts[7] += int(D0 == D2 == 0)
            print("integer recheck", p, L, A, "D0,D2 zero:", D0 == 0, D2 == 0,
                  flush=True)
            if D0 == D2 == 0:
                print("CERTIFICATE", p, n, L, A, "sum_V=(0,0)",
                      "D_n-4 =", hex(difference(n, L, A, 2)), flush=True)
                raise SystemExit
    return counts

print("counts: primes, periods, four-sets, top mod P, joint mod P, "
      "top mod P and Q, integer top zeros, integer joint zeros", flush=True)
total = [0]*8
last = None
for lower in range(8192, LIMIT, 8192):
    band = [0]*8
    for p in primerange(lower+1, min(lower+8192, LIMIT)+1):
        if p % 30 != 1:
            continue
        result = search(p)
        band = [a+b for a,b in zip(band, result)]
        total = [a+b for a,b in zip(total, result)]
        last = p
        if monotonic()-start >= 225:
            break
    print("band", lower, "through", last, band, flush=True)
    if monotonic()-start >= 225:
        break
print("TOTAL", total, "last prime", last, "seconds", round(monotonic()-start, 2))
```
