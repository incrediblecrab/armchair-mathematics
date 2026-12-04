```python
from math import comb, factorial, isqrt
from fractions import Fraction
import numpy as np
from sympy import prevprime

ns = (211, 257, 307)
bands = {n: range(isqrt(4*n) + 9, isqrt(10*n - 1) + 1) for n in ns}
widths = {j for band in bands.values() for k in band for j in (k-1, k, k+1)}
Mmax, W = 2*max(ns), max(widths)
N = Mmax + W  # One coefficient is lost per Toda step.
fac = [factorial(a) for a in range(Mmax + 1)]
P = {j: [0]*(Mmax + 1) for j in widths}
idx = np.arange(N, dtype=np.int64)

def reciprocal(f, d, p):
    h = np.ones(1, dtype=np.int64)  # f[0] = 1
    while len(h) < d:
        i = len(h)
        end = min(2*i, d)
        err = np.convolve(f[:end], h)[i:end] % p
        correction = -np.convolve(h[:end-i], err)[:end-i] % p
        h = np.concatenate((h, correction))
    return h

mod, p, primes = 1, 2**26, 0
while mod <= fac[Mmax]:
    p = int(prevprime(p))
    assert p > N and N*(p-1)**2 < 2**63
    cinv = pow(mod % p, -1, p)
    fact = np.ones(N, dtype=np.int64)
    for i in range(1, N):
        fact[i] = fact[i-1]*i % p
    ifact = np.empty_like(fact)
    ifact[-1] = pow(int(fact[-1]), -1, p)
    for i in range(N-1, 0, -1):
        ifact[i-1] = ifact[i]*i % p
    fact2 = fact[:Mmax+1]**2 % p

    prev = np.zeros(N, dtype=np.int64)
    prev[0] = 1
    f = ifact**2 % p  # F_1; prev is F_0.
    for j in range(1, W+1):
        if j == 2:
            for a in (4, 37, 211, Mmax):
                assert int(f[a]*fact2[a] % p) == comb(2*a, a)//(a+1) % p
        if j in widths:
            residues = ((f[:Mmax+1] - prev[:Mmax+1]) % p * fact2 % p).tolist()
            row = P[j]
            for a in range(j, Mmax+1):
                x = row[a]
                row[a] = x + mod*((cinv*(residues[a] - x % p)) % p)
            assert not any(residues[:j])
        if j == W:
            break

        # F_{j+1} F_{j-1} = F_j (z F_j')' - z (F_j')^2.
        d = len(f) - 1
        i = idx[1:d+1]
        df = f[1:]*i % p
        num = np.convolve(f[:d], df*i % p)[:d].copy()
        num[1:] -= np.convolve(df, df)[:d-1]
        num %= p
        nxt = num if j == 1 else np.convolve(num, reciprocal(prev, d, p))[:d] % p
        assert nxt[0] == 1
        prev, f = f, nxt
    mod *= p
    primes += 1

assert all(row[j] == 1 and row[j+1] == j*j and
           all(0 <= x <= bound for x, bound in zip(row, fac))
           for j, row in P.items())
print("CRT:", primes, "primes;", mod.bit_length(), "bits;", "product > 614!:", mod > fac[614])

scale = 10**15
def scaled(q):
    return scale*q.numerator // q.denominator

for n, band in bands.items():
    M = 2*n
    m = n + isqrt(4*n - 1) + 1
    js = range(band.start-1, band.stop+1)
    weights = [n**a * (fac[M]//fac[a])**2 for a in range(M+1)]
    # H_j and E use the common denominator (M!)^2 (M+1)(M+2-n).
    H = {j: (M+1)*(M+2-n)*sum(P[j][a]*weights[a] for a in range(j, M+1))
         for j in js}
    E = n**(M+1)*(M+2)*fac[M]
    print(f"\nn={n}, m={m}, M={M}; ratio columns are floors after scaling by {scale}")
    print("k  L  fixed_R  poisson_lower  poisson_upper  fixed_vs_poisson  gap_sign")
    ratios, Ls = {}, {}
    for k in band:
        u, v, w = (P[j][n] for j in (k-1, k, k+1))
        D = v*v - u*w
        R = ratios[k] = Fraction(v*v, u*w)
        L = Ls[k] = Fraction(n*P[k][m+1], (m+1)**2*P[k][m])
        lo = Fraction(H[k]**2, (H[k-1]+E)*(H[k+1]+E))
        hi = Fraction((H[k]+E)**2, H[k-1]*H[k+1])
        assert lo <= hi
        print(k, scaled(L), scaled(R), scaled(lo), scaled(hi),
              "below" if R < lo else "above" if R > hi else "unresolved",
              (D > 0) - (D < 0))
        if D < 0:
            print("COUNTEREXAMPLE n,k,three counts,gap:", n, k, u, v, w, D)
    print("L=1 brackets:", [(k, k+1) for k in band if k+1 in band
                              and (Ls[k]-1)*(Ls[k+1]-1) <= 0])
    k = min(band, key=ratios.get)
    print("minimum fixed R at k =", k, "; scaled floor =", scaled(ratios[k]))
```
