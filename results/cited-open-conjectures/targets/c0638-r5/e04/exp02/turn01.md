```python
from math import comb, factorial
from fractions import Fraction
from collections import defaultdict
from sympy import prevprime
import numpy as np

cases = []
for k in range(54, 65):
    target = factorial(k)
    lo, hi = k - 1, k * k
    while hi - lo > 1:
        m = (lo + hi) // 2
        if comb(m, k) >= target:
            hi = m
        else:
            lo = m
    assert comb(hi - 1, k) < target <= comb(hi, k)
    cases.extend((hi + offset, k, offset) for offset in (-1, 0, 1))

N = max(n for n, k, offset in cases)
W = max(k + 1 for n, k, offset in cases)
D = N + W - 1  # Each Toda step consumes one degree.
needed = defaultdict(set)
for n, k, offset in cases:
    for w in range(k - 2, k + 2):
        needed[w].add(n)

fac = [1]
for i in range(1, D + 1):
    fac.append(fac[-1] * i)
cat_N = comb(2 * N, N) // (N + 1)
idx = np.arange(D + 1, dtype=np.int64)
B = 32

def divide(rhs, den, inv_block, p):
    # Solve den*out = rhs in blocks, subtracting each solved block from the tail.
    L = len(rhs)
    out = np.empty(L, dtype=np.int64)
    for a in range(0, L, B):
        b = min(B, L - a)
        v = np.convolve(rhs[a:a+b] % p, inv_block[:b])[:b] % p
        out[a:a+b] = v
        if a + b < L:
            rhs[a+b:] -= np.convolve(v, den[:L-a])[b:L-a]
    return out

S = {(n, w): 0 for w in needed for n in needed[w]}
modulus, p, num_primes = 1, 1 << 26, 0
assert (D + 2) * p * p < 2**63  # Includes accumulated block subtractions.
while modulus <= fac[N]:
    p = int(prevprime(p))
    assert p > D
    invfac = np.empty(D + 1, dtype=np.int64)
    invfac[D] = pow(fac[D] % p, -1, p)
    for i in range(D, 0, -1):
        invfac[i - 1] = int(invfac[i]) * i % p
    inv_exp = invfac[:B].copy()
    inv_exp[1::2] = -inv_exp[1::2] % p
    prev = np.zeros(D + 1, dtype=np.int64)
    prev[0] = 1
    f = invfac * invfac % p  # F_1 = sum z^i/(i!)^2.
    crt_inverse = pow(modulus, -1, p)

    for w in range(1, W + 1):
        for n in needed.get(w, ()):
            residue = int(f[n]) * (fac[n] % p)**2 % p
            old = S[n, w]
            S[n, w] = old + modulus * ((residue - old) * crt_inverse % p)
        assert int(f[w+1]) * (fac[w+1] % p)**2 % p == (fac[w+1] - 1) % p
        if w == 2:
            assert int(f[N]) * (fac[N] % p)**2 % p == cat_N % p
        if w == W:
            break

        # F_{w+1} F_{w-1} = F_w (z F'_w)' - z (F'_w)^2, from (2.47).
        L = len(f) - 1
        j = idx[1:L+1]
        derivative = j * f[1:] % p
        rhs = np.convolve(j * derivative % p, f[:L])[:L]
        rhs[1:] -= np.convolve(derivative, derivative)[:L-1]
        rhs %= p
        if w - 1 >= B - 1:
            inv_block = inv_exp  # F_{w-1} agrees with exp(z) through degree w-1.
        else:
            inv_block = np.empty(B, dtype=np.int64)
            inv_block[0] = 1
            for i in range(1, B):
                inv_block[i] = -int(prev[1:i+1] @ inv_block[i-1::-1]) % p
        prev, f = f, divide(rhs, prev, inv_block, p)

    modulus *= p
    num_primes += 1

assert modulus > fac[N]
print("CRT primes, product bits, max n, max n! bits:",
      num_primes, modulus.bit_length(), N, fac[N].bit_length())

def curvature(x):
    return Fraction(x[1]**2, x[0] * x[2])

def floor12(x):
    return 10**12 * x.numerator // x.denominator

rows = []
print("k n offset | floor(10^12 times each of R(P), R(E), R(H), R(M), R(M)/R(H))")
for n, k, offset in cases:
    s = [S[n, w] for w in range(k - 2, k + 2)]
    assert 0 < s[0] < s[1] < s[2] < s[3] < fac[n]
    P = [s[i+1] - s[i] for i in range(3)]
    T = [fac[n] - s[i] for i in range(3)]
    E = [comb(n, j)**2 * fac[n-j] for j in (k-1, k, k+1)]
    H = [Fraction(a, b) for a, b in zip(P, T)]
    M = [Fraction(a, b) for a, b in zip(E, T)]
    rp, re, rh, rm = map(curvature, (P, E, H, M))
    assert re == Fraction((k+1)**2 * (n-k+1), k*k * (n-k))
    assert rp * rm == re * rh
    gap = P[1]**2 - P[0]*P[2]
    assert (gap < 0) == (rm > re*rh)
    rows.append((rp, rm/rh, n, k))
    print(k, n, offset, "|", *map(floor12, (rp, re, rh, rm, rm/rh)))
    if gap <= 0:
        print("EXACT NONPOSITIVE GAP: (n,k), three P counts, signed gap:",
              (n, k), *P, gap)

print("strictly positive gaps:", sum(rp > 1 for rp, _, _, _ in rows), "/", len(rows))
print("multiplicity erodes envelope:", sum(q > 1 for _, q, _, _ in rows), "/", len(rows))
rp, _, n, k = min(rows, key=lambda row: row[0])
print("minimum R(P): (n,k), floor(10^12 R(P)):", (n, k), floor12(rp))
_, q, n, k = max(rows, key=lambda row: row[1])
print("maximum R(M)/R(H): (n,k), floor(10^12 R(M)/R(H)):", (n, k), floor12(q))
```
