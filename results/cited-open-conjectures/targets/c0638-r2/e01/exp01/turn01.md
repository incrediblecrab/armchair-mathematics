```python
from math import comb, factorial, isqrt
import numpy as np
from sympy import prevprime

N, J = 256, 42
D = N + J
fac = [factorial(n) for n in range(N + 1)]
P = [[0] * (N + 1) for _ in range(J + 1)]
M, p, prime_count = 1, 1 << 27, 0

while M <= fac[N]:
    p = int(prevprime(p))
    assert p > D and (D + 1) * (p - 1)**2 < 1 << 63
    invM = pow(M % p, -1, p)
    f = [1] * (D + 1)
    for m in range(1, D + 1):
        f[m] = f[m - 1] * m % p
    invf = [1] * (D + 1)
    invf[D] = pow(f[D], -1, p)
    for m in range(D, 0, -1):
        invf[m - 1] = invf[m] * m % p
    fsq = np.array([x*x % p for x in f[:N + 1]], dtype=np.int64)
    prev = np.zeros(D + 1, dtype=np.int64)
    prev[0] = 1
    cur = np.array([x*x % p for x in invf], dtype=np.int64)

    for j in range(1, J + 1):
        residues = ((cur[:N + 1] - prev[:N + 1]) * fsq) % p
        P[j] = [x + M * (((int(r) - x) * invM) % p)
                for x, r in zip(P[j], residues, strict=True)]
        if j == J:
            break

        d = len(cur) - 1
        t = np.arange(1, d + 1, dtype=np.int64)
        deriv = (t * cur[1:]) % p
        num = np.convolve(cur[:d], (t * deriv) % p)[:d] % p
        num[1:] -= np.convolve(deriv, deriv)[:d - 1] % p

        # Divide by F_{j-1}, whose constant coefficient is 1.
        rev = prev[:d][::-1].copy()
        nxt = np.empty(d, dtype=np.int64)
        nxt[0] = int(num[0]) % p
        for m in range(1, d):
            used = int(np.dot(nxt[:m], rev[d - 1 - m:d - 1]))
            nxt[m] = (int(num[m]) - used) % p
        assert nxt[0] == 1
        prev, cur = cur, nxt

    M *= p
    prime_count += 1

for n in range(1, N + 1):
    row = [P[j][n] for j in range(1, J + 1)]
    assert all(0 <= x <= fac[n] for x in row)
    assert row[0] == 1 and row[1] == comb(2*n, n) // (n + 1) - 1
    assert sum(row) <= fac[n]
    if n <= J:
        assert sum(row) == fac[n] and row[n - 1] == 1 and not any(row[n:])
assert [P[j][6] for j in range(1, 7)] == [1, 131, 381, 181, 25, 1]

def less(a, b):
    return a[0] * b[1] < b[0] * a[1]

best, overall = {}, None
phase_sizes = [0] * 4
positive = zero = negative = q_decreases = 0
for n in range(51, N + 1):
    b = isqrt(4*n)
    h = isqrt(64*n) - 4*b  # floor(4 * fractional_part(2 sqrt(n)))
    phase_sizes[h] += 1
    last = None
    for q in range(3, 10):
        k = b + q
        L, C, U = (P[j][n] for j in (k - 1, k, k + 1))
        assert min(L, C, U) > 0
        a, d = C*C, L*U
        rec = (a, d, n, k)
        if (q, h) not in best or less(rec, best[q, h]):
            best[q, h] = rec
        if overall is None or less(rec, overall):
            overall = rec
        if last is not None:
            q_decreases += less(rec, last)
        last = rec
        positive += a > d
        zero += a == d
        negative += a < d
        if a < d:
            print("COUNTEREXAMPLE n,k,L,C,U,C^2-LU:", n, k, L, C, U, a-d)

scale = 10**10
def cell(rec):
    a, d, n, k = rec
    return n, k, scale*a // d

print("CRT primes, product bits, 256! bits:", prime_count, M.bit_length(), fac[N].bit_length())
print("positive, zero, negative:", positive, zero, negative)
print("phase sizes:", phase_sizes)
print("strict decreases in R from q to q+1:", q_decreases, "of", 206*6)
print("Cells: (n, k, floor(10^10 R_min)); quartiles in phase order")
for q in range(3, 10):
    print(q, [cell(best[q, h]) for h in range(4)])
print("global minimum:", cell(overall))
a, d, n, k = overall
print("exact global-minimum neighboring masses:", *(P[j][n] for j in (k-1, k, k+1)))
print("exact global-minimum signed minor:", a-d)
```
