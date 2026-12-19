```python
from math import comb, factorial
import numpy as np
from sympy import nextprime

N, W = 181, 11
L = 2*N + 1
F = [factorial(s) for s in range(N+1)]

def residues(p):
    # All convolution and dot-product accumulators fit in signed int64.
    assert L*(p-1)**2 < 2**63
    def mul(a, b):
        return np.convolve(a, b)[:L] % p

    def inv(a):
        assert a[0] == 1
        b = np.zeros(L, dtype=np.int64)
        b[0] = 1
        for t in range(1, L):
            b[t] = -int(a[1:t+1] @ b[t-1::-1]) % p
        return b

    fi = [0]*L
    fi[-1] = pow(factorial(L-1), -1, p)
    for t in range(L-1, 0, -1):
        fi[t-1] = fi[t]*t % p
    bessel = []
    for r in range(W):
        b = np.zeros(L, dtype=np.int64)
        b[r::2] = [fi[t]*fi[t+r] % p for t in range((L-1-r)//2+1)]
        bessel.append(b)

    # Symmetric elimination: each successive pivot product is the
    # determinant of the corresponding leading principal Gessel matrix.
    A = [[bessel[i-j] for j in range(i+1)] for i in range(W)]
    det = np.zeros(L, dtype=np.int64)
    det[0] = 1
    f2 = np.array([(f % p)**2 % p for f in F], dtype=np.int64)
    for h in range(W):
        pivot = A[h][h]
        det = mul(det, pivot)
        assert not np.any(det[1::2])
        yield det[::2]*f2 % p
        if h+1 < W:
            ip = inv(pivot)
            for i in range(h+1, W):
                factor = mul(A[i][h], ip)
                for j in range(h+1, i+1):
                    A[i][j] = (A[i][j] - mul(factor, A[j][h])) % p

U = [[0]*(N+1) for _ in range(W+1)]
U[0][0] = 1
M, p, primes = 1, 10**8, []
while M <= F[N]:
    p = int(nextprime(p))
    primes.append(p)
    im = pow(M, -1, p)
    for j, row in enumerate(residues(p), 1):
        U[j] = [a + M*(((int(b)-a)*im) % p) for a,b in zip(U[j], row)]
    M *= p

for s in range(N+1):
    assert U[1][s] == 1
    assert U[2][s] == comb(2*s, s)//(s+1)
    assert all(U[j-1][s] <= U[j][s] <= F[s] for j in range(1,W+1))
    if s <= W:
        assert U[max(1,s)][s] == F[s]
P = [[0] + [U[j][s]-U[j-1][s] for j in range(1,W+1)] for s in range(N+1)]
assert P[10][1:11] == [1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
print("CRT: successive primes", primes[0], "through", primes[-1],
      "count", len(primes), "product bits", M.bit_length(), "181! bits", F[N].bit_length())

for k in range(3,7):
    d = 2*k
    signs = [[0,0,0] for _ in range(3)]
    smallest = closest = first_negative = None
    for m in range(60,181):
        for n in range(m,181):
            left = sum(P[m-1][i]*P[n+1][d-i] for i in range(1,d))
            right = sum(P[m][i]*P[n][d-i] for i in range(1,d))
            delta = left-right
            equal = P[m-1][k]*P[n+1][k] - P[m][k]*P[n][k]
            unequal = delta-equal
            for counts,v in zip(signs, (delta,equal,unequal)):
                counts[1+(v>0)-(v<0)] += 1
            if smallest is None or delta < smallest[0]:
                smallest = delta,m,n,equal,unequal
            if closest is None or delta*closest[1] < closest[0]*right:
                closest = delta,right,m,n
            if delta < 0 and first_negative is None:
                first_negative = m,n,d,left,right,equal,unequal,delta
    assert all(sum(counts) == 7381 for counts in signs)
    print("degree", d, "(-,0,+) counts for total, equal, unequal:", signs)
    delta,m,n,equal,unequal = smallest
    print("minimum total at", (m,n), "=", delta, "; equal =", equal, "; unequal =", unequal)
    delta,right,m,n = closest
    print("minimum total/right at", (m,n), "; floor(10^12 * total/right) =", 10**12*delta//right)
    if first_negative is not None:
        print("COUNTEREXAMPLE (m,n,d,left,right,equal,unequal,delta):", first_negative)
```
