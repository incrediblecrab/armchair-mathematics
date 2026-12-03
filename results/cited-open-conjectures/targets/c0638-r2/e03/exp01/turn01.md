```python
from math import comb, factorial, gcd, isqrt
from sympy import prevprime
import numpy as np

N = 512
K = [min(n - 1, max(64, 1 + isqrt(15*n - 1))) if n else 0
     for n in range(N + 1)]
J = max(K) + 1
L = N + J - 1
fac = [factorial(n) for n in range(N + 1)]
mass = [[0] * (max(0, k) + 2) for k in K]
idx = np.arange(L + 1, dtype=np.int64)

def inverse_series(f, length, p):
    # f[0] = 1. Newton lifting only needs the new high coefficients.
    g = np.ones(1, dtype=np.int64)
    while len(g) < length:
        m = len(g)
        t = min(2*m, length)
        err = np.convolve(f[:t], g)[m:t] % p
        high = -np.convolve(g[:t-m], err)[:t-m] % p
        g = np.concatenate((g, high))
    return g

def residues(p):
    # Every integer convolution fits in signed int64, before reduction.
    assert (L + 1)*(p - 1)**2 < 2**63 and p > L
    f = [1]
    for i in range(1, L + 1):
        f.append(f[-1]*i % p)
    fi = [0] * (L + 1)
    fi[L] = pow(f[L], -1, p)
    for i in range(L, 0, -1):
        fi[i-1] = fi[i]*i % p
    f = np.array(f[:N+1], dtype=np.int64)**2 % p
    cur = np.array(fi, dtype=np.int64)**2 % p  # F_1
    prev = np.zeros_like(cur)
    prev[0] = 1                               # F_0
    out = np.zeros((N+1, J+1), dtype=np.int64)
    for j in range(1, J + 1):
        out[:, j] = f*(cur[:N+1] - prev[:N+1]) % p
        if j == J:
            break
        # Radial Toda (2.47):
        # F_{j-1} F_{j+1} = F_j (z F_j')' - z (F_j')^2.
        s = len(cur) - 1
        d = cur[1:]*idx[1:s+1] % p
        num = np.convolve(cur[:s], d*idx[1:s+1] % p)[:s].copy()
        num[1:] -= np.convolve(d[:s-1], d[:s-1])[:s-1]
        nxt = num % p
        if j > 1:
            nxt = np.convolve(nxt, inverse_series(prev, s, p))[:s] % p
        prev, cur = cur, nxt
    return out

def sweep(lo, hi):
    best = None
    tested = band = decreasing_rows = comparable_rows = ties = 0
    for n in range(lo, hi + 1):
        a = mass[n]
        assert a[1] == 1 and a[2] == comb(2*n, n)//(n+1) - 1
        assert all(x > 0 for x in a[1:])
        if K[n] + 1 == n:
            assert sum(a) == fac[n] and a[n] == 1
        else:
            assert sum(a) < fac[n] and K[n] >= 64 and K[n]**2 >= 15*n
        start = isqrt(4*n) + 10   # first k strictly beyond the old shoulder
        last = None
        decreasing = True
        for k in range(2, K[n] + 1):
            x, y = a[k]**2, a[k-1]*a[k+1]
            tested += 1
            if x < y:
                print("NEGATIVE", n, k, "triple", a[k-1:k+2], "D", x-y, flush=True)
                raise SystemExit
            ties += (x == y)
            if best is None or x*best[1] < best[0]*y:
                best = (x, y, n, k)
            if k >= start:
                band += 1
                if last is not None and x*last[1] >= last[0]*y:
                    decreasing = False
                last = (x, y)
        if K[n] >= start + 1:
            comparable_rows += 1
            decreasing_rows += decreasing
    x, y, n, k = best
    print("range", (lo, hi), "tested", tested, "equalities", ties,
          "past_shoulder", band, "strictly_decreasing_band_rows",
          (decreasing_rows, comparable_rows), "argmin", (n, k),
          "floor(10^20 R)", 10**20*x//y, flush=True)
    return best

M = 1
p = 2**26
primes = 0
first = None
while M <= fac[N]:
    p = int(prevprime(p))
    tab = residues(p)
    inv = pow(M, -1, p)
    for n in range(3, N + 1):
        if M > fac[n]:
            continue  # these masses have already been uniquely reconstructed
        a = mass[n]
        rr = tab[n, 1:len(a)].tolist()
        a[1:] = [v + M*((((r-v) % p)*inv) % p) for v, r in zip(a[1:], rr)]
    M *= p
    primes += 1
    if first is None and M > fac[256]:
        print("CRT milestone 256:", primes, "primes,", M.bit_length(), "bits", flush=True)
        first = sweep(3, 256)

print("CRT milestone 512:", primes, "primes,", M.bit_length(), "bits", flush=True)
second = sweep(257, 512)
x, y, n, k = first if first[0]*second[1] <= second[0]*first[1] else second
g = gcd(x, y)
print("overall exact minimum at", (n, k))
print("numerator", x//g)
print("denominator", y//g)
```
