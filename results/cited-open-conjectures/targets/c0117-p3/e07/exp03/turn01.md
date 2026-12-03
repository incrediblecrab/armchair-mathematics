```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
import numpy as np
from sympy import prevprime

N = 321
fact = [factorial(t) for t in range(N + 1)]
ti, ki = np.tril_indices(N)
ti, ki = ti + 1, ki + 1

def dotrows(a, b):
    return np.einsum("ij,ij->i", a, b, optimize=False)

def row_residues(p):
    # F_k(u) = sum A_t(k) u^t/(t!)^2, u=z^2.
    # Radial Toda: F_{k-1} F_{k+1} = F_k (u F_k')' - u (F_k')^2.
    # At degree t-1 the only unknown on the right is t^2 [u^t]F_k.
    a = np.zeros((N + 1, N + 1), dtype=np.int64)
    b = np.zeros_like(a)  # b[k,h] = h*a[k,h] mod p
    c = np.zeros_like(a)  # c[k,h] = h^2*a[k,h] mod p
    a[:, 0] = 1
    invfac = 1
    for t in range(1, N + 1):
        inv = pow(t, -1, p)
        invfac = invfac * inv % p
        a[t:, t] = invfac  # A_t(k)=t! when k>=t; F_0=1
        if t > 1:
            left = dotrows(a[:t-1, :t], a[2:t+1, t-1::-1])
            quad = dotrows(b[1:t, 1:t], b[1:t, t-1:0:-1])
            known = dotrows(a[1:t, 1:t], c[1:t, t-1:0:-1])
            a[1:t, t] = ((left + quad - known) % p) * (inv * inv % p) % p
        b[:, t] = t * a[:, t] % p
        c[:, t] = t * b[:, t] % p
    fac2 = np.array([(f % p)**2 % p for f in fact], dtype=np.int64)
    return (a[ki, ti] - a[ki-1, ti]) * fac2[ti] % p

M, p, prime_count = 1, 1 << 26, 0
assert 3 * N * p**2 < 2**63  # all dot products and their sums fit int64
entries = np.zeros(len(ti), dtype=object)
while M <= fact[N]:
    p = int(prevprime(p))
    residues = row_residues(p)
    step = (residues - np.asarray(entries % p, dtype=np.int64)) * pow(M, -1, p) % p
    entries += step.astype(object) * M
    M *= p
    prime_count += 1

P = [[1]]
pos = 0
for t in range(1, N + 1):
    row = [0] + entries[pos:pos+t].tolist()
    pos += t
    assert min(row[1:]) > 0 and sum(row) == fact[t]
    assert row[1] == row[-1] == 1
    if t >= 2:
        assert row[2] == comb(2*t, t)//(t+1) - 1
        assert row[t-1] == (t-1)**2
    P.append(row)
assert P[10][1:] == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
print("CRT primes, modulus bits, 321! bits:", prime_count, M.bit_length(), fact[N].bit_length())

@lru_cache(None)
def coefficient(s, t, d):
    terms = [(h, P[s][h] * P[t][d-h])
             for h in range(max(1, d-t), min(s, d-1)+1)]
    peak = max(v for h, v in terms)
    return sum(v for h, v in terms), tuple(h for h, v in terms if v == peak)

all_minima = []
for gap in (24, 48, 72):
    signs, offsets, actual_order, switches = Counter(), Counter(), Counter(), Counter()
    seen, crossovers = set(), []
    for n in range(301, 321):
        m = n - gap
        for i in range(m//2+1, m//2+5):
            j = next(j for j in range(1, n+1)
                     if (m-i)*j*j >= (i+1)**2*(n-j+1))
            if 2*j >= n:
                continue
            x = P[m][i+1] * P[n][j-1] - P[m][i] * P[n][j]
            actual_order[(x > 0) - (x < 0)] += 1
            local, modes = [], []
            for off in (-1, 0, 1):
                d = i + j + off
                A, _ = coefficient(m-1, n+1, d)
                B, mode = coefficient(m, n, d)
                local.append((Fraction(A, B), m, n, d, i, j, off))
                modes.append(mode)
                if (m,n,d) not in seen:
                    seen.add((m,n,d))
                    signs[(A > B) - (A < B)] += 1
                    if A < B:
                        print("COUNTEREXAMPLE (m,n,d), A, B, D:", (m,n,d), A, B, A-B)
            switches[modes[0] == (i,) and modes[2] == (i+1,)] += 1
            best = min(local)
            offsets[best[-1]] += 1
            crossovers.append(best)
    best = min(crossovers)
    all_minima.append(best)
    R = best[0]
    print("gap", gap, "retained", len(crossovers), "degree visits", 3*len(crossovers),
          "distinct signs", dict(signs), "minimizing offsets", dict(offsets))
    print(" actual center neighboring-product signs", dict(actual_order),
          "strict mode i to i+1 across window", dict(switches))
    print(" minimum (m,n,d,i,j,offset)", best[1:],
          "floor(10^12*ratio)", 10**12*R.numerator//R.denominator)
best = min(all_minima)
print("global minimizing (m,n,d,i,j,offset):", best[1:])
print("exact global minimum numerator:", best[0].numerator)
print("exact global minimum denominator:", best[0].denominator)
```
