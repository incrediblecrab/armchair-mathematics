```python
from math import factorial, comb
from fractions import Fraction
import numpy as np
from sympy import prevprime

N, K = 201, 13
L = N + 1
facts = [factorial(s) for s in range(L)]
U = [[0] * L for _ in range(K + 1)]
U[0][0] = 1
M, p, prime_count = 1, 2**26, 0

while M <= facts[N]:
    p = int(prevprime(p))
    assert p > 402 and L * (p - 1)**2 < 2**63
    crt_inv = pow(M % p, -1, p)

    def mul(a, b):
        return np.convolve(a, b)[:L] % p

    def unit_inverse(a):
        assert a[0] == 1
        v = np.zeros(L, dtype=np.int64)
        v[0] = 1
        for r in range(1, L):
            v[r] = -int(a[1:r+1] @ v[r-1::-1]) % p
        return v

    f = np.array([a % p for a in facts], dtype=np.int64)
    f2 = f * f % p
    invf = np.array([pow(factorial(i) % p, -1, p)
                     for i in range(L + K)], dtype=np.int64)

    # Conjugate Gessel's matrix by diag(1,z,z^2,...), writing t=z^2.
    # Entry (i,j) becomes t^max(j-i,0) sum_r t^r/(r!(r+|i-j|)!).
    base = [invf[:L] * invf[d:d+L] % p for d in range(K)]
    A = []
    for i in range(K):
        row = []
        for j in range(K):
            shift = max(j - i, 0)
            a = np.zeros(L, dtype=np.int64)
            a[shift:] = base[abs(i-j)][:L-shift]
            row.append(a)
        A.append(row)

    # The constant matrix is unit lower triangular, so no pivoting is needed.
    det = np.zeros(L, dtype=np.int64)
    det[0] = 1
    for h in range(K):
        pivot = A[h][h]
        det = mul(det, pivot)
        residues = det * f2 % p
        col = U[h+1]
        for s, r in enumerate(residues):
            col[s] += M * (((int(r) - col[s]) * crt_inv) % p)
        if h + 1 < K:
            inv = unit_inverse(pivot)
            for i in range(h+1, K):
                factor = mul(A[i][h], inv)
                for j in range(h+1, K):
                    A[i][j] = (A[i][j] - mul(factor, A[h][j])) % p
    M *= p
    prime_count += 1

P = [[0] * L] + [[a-b for a, b in zip(U[j], U[j-1])]
                  for j in range(1, K+1)]
for s in range(1, L):
    assert U[1][s] == 1 and U[2][s] == comb(2*s, s)//(s+1)
    assert all(0 <= U[j-1][s] <= U[j][s] <= facts[s] for j in range(1, K+1))
    if s <= K:
        assert U[K][s] == facts[s]
assert (P[7][18], P[13][18]) == (1631788075873114, 4166173834)
print("CRT primes:", prime_count, "product bits:", M.bit_length())

for k in range(4, 8):
    rows = []
    for n in range(18, 201):
        js = range(1, 2*k)
        terms = [P[j][n-1]*P[2*k-j][n+1] - P[j][n]*P[2*k-j][n] for j in js]
        B = terms[k-1]
        R = sum(terms) - B
        den = sum(P[j][n]*P[2*k-j][n] for j in js)
        rows.append((n, B, R, B+R, Fraction(B+R, den)))

    print("k =", k)
    for i, label in [(1, "balanced"), (2, "remaining"), (3, "total")]:
        neg = [r[0] for r in rows if r[i] < 0]
        zeros = [r[0] for r in rows if r[i] == 0]
        print(label, "negative n:", neg, "zero n:", zeros)
    low = min(rows, key=lambda r: r[3])
    print("minimum total (n, balanced, remaining, total):", low[:4])
    tight = min(rows, key=lambda r: r[4])
    print("minimum total/[x^(2k)]P_n^2: n, floor in ppm:",
          tight[0], (10**6 * tight[4]) // 1)
    deficits = [r for r in rows if r[1] < 0 and r[2] > 0]
    if deficits:
        worst = max(deficits, key=lambda r: Fraction(-r[1], r[2]))
        print("largest balanced deficit/offset (n, balanced, remaining, total):", worst[:4])
    if low[3] < 0:
        n = low[0]
        print("certificate rows, j=1 through", 2*k-1)
        for s in (n-1, n, n+1):
            print(s, [P[j][s] for j in range(1, 2*k)])
```
