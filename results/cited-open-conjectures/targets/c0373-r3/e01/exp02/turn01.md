```python
from math import comb, factorial, isqrt
import numpy as np
from sympy import nextprime

N, M = 144, 32
T = 2*N + 1
facts = [factorial(n) for n in range(N+1)]

def gessel_mod(p):
    def mul(a, b, t=T):
        return np.convolve(a[:t], b[:t])[:t] % p

    def reciprocal(a):
        assert a[0] == 1
        g = np.ones(1, dtype=np.int64)
        while len(g) < T:
            t = min(2*len(g), T)
            e = -mul(a, g, t)
            e[0] += 2
            g = mul(g, e % p, t)
        return g

    assert T*(p-1)**2 < 2**63
    invfac = np.ones(T, dtype=np.int64)
    for i in range(1, T):
        invfac[i] = int(invfac[i-1]) * pow(i, -1, p) % p
    moments = []
    for d in range(M):
        a = np.zeros(T, dtype=np.int64)
        j = np.arange((T-1-d)//2 + 1)
        a[2*j+d] = invfac[j]*invfac[j+d] % p
        moments.append(a)

    # Symmetric Toeplitz bordering: E = D_h / D_{h-1} at loop entry.
    one = np.zeros(T, dtype=np.int64)
    one[0] = 1
    E = moments[0]
    D = [one, E]
    q = [one]
    for h in range(1, M):
        s = moments[h].copy()
        for j in range(1, h):
            s += mul(q[j], moments[h-j])
        K = (-mul(s % p, reciprocal(E))) % p
        q = [one] + [(q[j] + mul(K, q[h-j])) % p
                     for j in range(1, h)] + [K]
        E = (E - mul(E, mul(K, K))) % p
        D.append(mul(D[-1], E))

    scales = np.array([(f % p)**2 % p for f in facts], dtype=np.int64)
    return [(d[::2]*scales) % p for d in D]

C = [[0]*(N+1) for _ in range(M+1)]
modulus, p, primes_used = 1, 100_000_000, 0
while modulus <= facts[N]:
    p = int(nextprime(p))
    residues = gessel_mod(p)
    inv = pow(modulus, -1, p)
    for row, rs in zip(C, residues):
        for n, residue in enumerate(rs):
            row[n] += modulus * (((int(residue) - row[n])*inv) % p)
    modulus *= p
    primes_used += 1

for n, f in enumerate(facts):
    assert C[2][n] == comb(2*n, n)//(n+1)
    assert all(0 <= C[m-1][n] <= C[m][n] <= f for m in range(1, M+1))
    if n <= M:
        assert C[n][n] == f
assert [C[k][4]-C[k-1][4] for k in range(1, 5)] == [1, 13, 9, 1]
print("CRT primes, product bits, 144! bits:", primes_used, modulus.bit_length(),
      facts[N].bit_length())

signs = [[0, 0, 0] for _ in range(5)]  # negative, zero, positive
weakest = [None]*5
first_negative = None
for n in range(61, N+1):
    center = isqrt(4*n)
    lo, hi = center-8, center+4
    start = lo-4
    a = [C[k][n]-C[k-1][n] for k in range(start, hi+5)]
    row_margins = []
    for r in range(1, 5):
        b = [v*v-u*w for u, v, w in zip(a, a[1:], a[2:])]
        row_min = None
        for k in range(lo, hi+1):
            den = a[k-start]**2
            num = b[k-start-1]
            signs[r][(num > 0) - (num < 0) + 1] += 1
            if num < 0 and first_negative is None:
                base = [C[j][n]-C[j-1][n] for j in range(k-r, k+r+1)]
                first_negative = (n, k, r, base, num)
            if den:
                old = weakest[r]
                if old is None or num*old[1] < old[0]*den:
                    weakest[r] = (num, den, n, k)
                ppm = (10**6*num)//den
                row_min = ppm if row_min is None else min(row_min, ppm)
        row_margins.append(row_min)
        start, a = start+1, b
    if n in (61, 100, 144):
        print("n, minimum normalized margins in ppm (floored), orders 1-4:",
              n, row_margins)

for r in range(1, 5):
    num, den, n, k = weakest[r]
    print("order, (-,0,+), weakest (n,k), floor(10^6 * L^r/(L^(r-1))^2):",
          r, signs[r], (n, k), (10**6*num)//den)
print("first negative (n,k,r, P[n,k-r:k+r inclusive], exact iterate):", first_negative)
```
