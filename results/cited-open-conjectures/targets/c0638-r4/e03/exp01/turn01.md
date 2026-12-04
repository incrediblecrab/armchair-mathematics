```python
from math import comb, factorial
import numpy as np
from sympy import prevprime

N = 512
def priority(n, k):
    return k*k > 4*n and (k-1)**2 < 15*n

pairs = [(n, k) for n in range(3, N+1) for k in range(2, n)
         if k-1 < 64 or (k-1)**2 < 15*n]
pairs.sort(key=lambda nk: not priority(*nk))
J = 1 + max(k for n, k in pairs)
L = N + J - 1
fac = [factorial(n) for n in range(L+1)]
idx = np.arange(L+1, dtype=np.int64)
U = np.zeros((J+1, N+1), dtype=object)
R = np.empty(U.shape, dtype=np.int64)
M, p, num_primes = 1, 2**26, 0
assert (L+1)*p*p < 2**63

while M <= fac[N]:
    p = int(prevprime(p))
    f = np.array([v % p for v in fac], dtype=np.int64)
    fsq = f[:N+1]**2 % p
    ifac = np.empty(L+1, dtype=np.int64)
    ifac[L] = pow(int(f[L]), -1, p)
    for m in range(L, 0, -1):
        ifac[m-1] = ifac[m]*m % p
    prev = np.zeros(L+1, dtype=np.int64)
    prev[0] = 1
    cur = ifac**2 % p
    R[0] = prev[:N+1]
    R[1] = 1
    for j in range(1, J):
        # z F_{j-1} F_{j+1} = F_j theta^2 F_j - (theta F_j)^2.
        s = len(cur)
        d = cur*idx[:s] % p
        dd = d*idx[:s] % p
        numerator = (np.convolve(cur, dd)[1:s] -
                     np.convolve(d, d)[1:s]) % p
        q = np.empty(s-1, dtype=np.int64)
        if j == 1:
            q[:] = numerator
        else:
            rev = prev[1:s-1][::-1].copy()
            end = len(rev)
            q[0] = numerator[0]
            for m in range(1, s-1):
                q[m] = (int(numerator[m]) - int(q[:m] @ rev[end-m:])) % p
        assert q[0] == 1
        R[j+1] = q[:N+1]*fsq % p
        prev, cur = cur, q
    delta = (R - (U % p).astype(np.int64)) % p
    delta = delta*pow(M, -1, p) % p
    U += delta.astype(object)*M
    M *= p
    num_primes += 1

for n in range(N+1):
    assert U[0,n] == int(n == 0) and U[1,n] == 1
    assert U[2,n] == comb(2*n, n)//(n+1)
    assert all(0 <= U[j,n] <= fac[n] for j in range(J+1))
    assert all(U[j,n] < U[j+1,n] for j in range(min(n,J)))
    assert all(U[j,n] == fac[n] for j in range(n,J+1))

best = {}
ties = {}
def record(key, n, k, D, B):
    if key not in best:
        cmp = -1
    else:
        _, _, d, b = best[key]
        cmp = D*b - d*B
    if cmp < 0:
        best[key] = (n,k,D,B)
        ties[key] = 1
    elif cmp == 0:
        ties[key] += 1

negative = zero = band_count = 0
for n,k in pairs:
    u0,u1,u2,u3 = U[k-2:k+2,n]
    a,b,c = u1-u0, u2-u1, u3-u2
    B = b*b
    D = B-a*c
    if D < 0:
        if negative == 0:
            print("COUNTEREXAMPLE n,k,a,b,c,D:", n,k,a,b,c,D)
        negative += 1
    zero += D == 0
    record("all",n,k,D,B)
    record(n,n,k,D,B)
    if priority(n,k):
        band_count += 1
        record("priority",n,k,D,B)

print("N, maximum cumulative index, CRT primes, CRT bits, N! bits:",
      N,J,num_primes,M.bit_length(),fac[N].bit_length())
print("interior pairs scanned, priority pairs, lemma-covered pairs skipped, negative, zero:",
      len(pairs),band_count,(N-1)*(N-2)//2-len(pairs),negative,zero)
for key in ("all","priority",64,128,256,384,512):
    n,k,D,B = best[key]
    print("minimum",key,"n,k",n,k,"ties",ties[key],
          "floor(10^30 D/P^2)",10**30*D//B)
```
