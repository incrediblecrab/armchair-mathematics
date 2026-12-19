```python
from math import factorial, comb
from fractions import Fraction
from collections import defaultdict
import numpy as np
from sympy import nextprime

N, K = 401, 9
W = N + 1
facts = [factorial(s) for s in range(W)]

def gessel_mod(p):
    assert W * (p - 1)**2 < 2**63
    f = [1]
    for j in range(1, W + K):
        f.append(f[-1] * j % p)
    fi = [0] * len(f)
    fi[-1] = pow(f[-1], -1, p)
    for j in range(len(f) - 1, 0, -1):
        fi[j - 1] = fi[j] * j % p
    fi = np.array(fi, dtype=np.int64)
    fsq = np.array([a*a % p for a in f[:W]], dtype=np.int64)

    def mul(a, b, w=W):
        return np.convolve(a, b)[:w] % p

    def unit_inverse(a):
        assert a[0] == 1
        b = np.ones(1, dtype=np.int64)
        while len(b) < W:
            w = min(2 * len(b), W)
            c = -mul(a[:w], b, w)
            c[0] += 2
            b = mul(b, c % p, w)
        return b

    # Conjugate the Bessel matrix by diag(1,t,t^2,...) and use x=t^2.
    entries = {}
    for h in range(1-K, K):
        shift = max(0, h)
        a = np.zeros(W, dtype=np.int64)
        q = W - shift
        a[shift:] = fi[:q] * fi[abs(h):abs(h)+q] % p
        entries[h] = a
    A = [[entries[i-j] for j in range(K)] for i in range(K)]
    det = np.ones(1, dtype=np.int64)
    rows = []
    for j in range(K):
        pivot = A[j][j]
        det = mul(det, pivot)
        rows.append((det * fsq % p).tolist())
        if j + 1 < K:
            inv = unit_inverse(pivot)
            for i in range(j+1, K):
                ratio = mul(A[i][j], inv)
                for h in range(j+1, K):
                    A[i][h] = (A[i][h] - mul(ratio, A[j][h])) % p
    return rows

U = [[0] * W for _ in range(K)]
M, p, primes = 1, 2**26, []
while M <= facts[N]:
    p = int(nextprime(p))
    primes.append(p)
    residues = gessel_mod(p)
    inv = pow(M, -1, p)
    for col, res in zip(U, residues):
        for s, (a, b) in enumerate(zip(col, res)):
            col[s] = a + M * (((b - a % p) * inv) % p)
    M *= p

P = [[0] * (K+1) for _ in range(W)]
for s in range(1, W):
    prev = 0
    for j, col in enumerate(U, 1):
        assert prev <= col[s] <= facts[s]
        P[s][j] = col[s] - prev
        prev = col[s]
    assert P[s][1] == 1 and P[s][2] == comb(2*s, s)//(s+1) - 1

# Independent Young-branching / RSK check of all nine columns through row 18.
dims = {(): 1}
for s in range(1, 19):
    nxt = defaultdict(int)
    for lam, f in dims.items():
        for i in range(len(lam)):
            if i == 0 or lam[i] < lam[i-1]:
                nxt[lam[:i] + (lam[i]+1,) + lam[i+1:]] += f
        nxt[lam+(1,)] += f
    dims = nxt
    row = [0] * (s+1)
    for lam, f in dims.items():
        row[lam[0]] += f*f
    assert sum(row) == facts[s]
    assert P[s] == (row + [0]*K)[:K+1]

print("CRT primes, first, last, product bits, 401! bits:",
      len(primes), primes[0], primes[-1], M.bit_length(), facts[N].bit_length())

for k in range(2, 6):
    d = 2*k
    count = zeros = negatives = center_largest = 0
    best = first_negative = None
    samples = {}
    for m in range(50, 251):
        local = None
        for n in range(m+3, 401):
            if (k-1)**m * (k+1)**n >= k**(m+n):
                break  # The competing/equal exponential ratio increases with n.
            left = [P[m-1][i] * P[n+1][d-i] for i in range(1, d)]
            right = [P[m][i] * P[n][d-i] for i in range(1, d)]
            L, R = sum(left), sum(right)
            D = L-R
            assert R > 0
            count += 1
            center_largest += right[k-1] == max(right)
            zeros += D == 0
            negatives += D < 0
            if D < 0 and first_negative is None:
                first_negative = (m,n,d,L,R)
            a, b = m*n*D, (n-m+1)*R
            if local is None or a*local[1] < local[0]*b:
                local = (a,b,m,n)
        if local is not None:
            if best is None or local[0]*best[1] < best[0]*local[1]:
                best = local
            if m in (50,150,250):
                samples[m] = (local[3], local[0]*10**9//local[1])
    a,b,m,n = best
    print("k, tested, zero, negative, center-largest:", k,count,zeros,negatives,center_largest)
    print("minimizing (m,n,d):", (m,n,d), "exact scaled minimum:", Fraction(a,b))
    print("floor(10^12 * minimum):", a*10**12//b)
    print("fixed-m minima: m -> (n, floor(10^9 * minimum)):", samples)
    if first_negative is not None:
        print("COUNTEREXAMPLE (m,n,d,L,R):", first_negative)
```
