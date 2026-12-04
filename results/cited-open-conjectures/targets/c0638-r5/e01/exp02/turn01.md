```python
from math import comb, factorial, isqrt
from fractions import Fraction
from hashlib import sha256
import numpy as np
from sympy import prevprime

N, D, H = 384, 440, 48
sizes = range(51, N + 1)
base = {n: isqrt(4*n) for n in sizes}
needed = {h: np.array([n for n in sizes if base[n] <= h <= base[n]+9],
                      dtype=np.intp) for h in range(1, H+1)}
counts = {(int(n), h): 0 for h, ns in needed.items() for n in ns}
fac = [factorial(i) for i in range(D+1)]
cat = [comb(2*i, i)//(i+1) for i in range(N+1)]
idx = np.arange(D+1, dtype=np.int64)
M, p, num_primes = 1, 2**26, 0

while M <= fac[N]:
    p = int(prevprime(p))
    assert p > D and (D+1)*(p-1)**2 < 2**63
    invM = pow(M, -1, p)
    scale = np.array([(v % p)**2 % p for v in fac], dtype=np.int64)
    prev = np.zeros(D+1, dtype=np.int64)
    prev[0] = 1
    f = np.array([pow(int(v), -1, p) for v in scale], dtype=np.int64)
    for h in range(1, H+1):
        assert (int(f[h]) - int(prev[h])) * int(scale[h]) % p == 1
        if h == 2:
            assert (f[:N+1]*scale[:N+1] % p).tolist() == [c % p for c in cat]
        ns = needed[h]
        rs = (f[ns]-prev[ns])*scale[ns] % p
        for n, r in zip(ns.tolist(), rs.tolist()):
            a = counts[n,h]
            counts[n,h] = a + M*((r-a)*invM % p)
        if h == H:
            break
        L = len(f)-1
        df = idx[1:L+1]*f[1:] % p
        rhs = np.convolve(f, idx[1:L+1]*df % p)[:L].copy()
        rhs[1:] -= np.convolve(df, df)[:L-1]
        rhs %= p
        q = np.empty(L, dtype=np.int64)
        assert prev[0] == 1
        q[0] = rhs[0]
        for i in range(1, L):
            q[i] = (rhs[i] - prev[1:i+1] @ q[i-1::-1]) % p
        prev, f = f, q
    M *= p
    num_primes += 1

assert all(0 < a <= fac[n] for (n,h), a in counts.items())
ratios = {}
for n in sizes:
    for j in range(1, 9):
        k = base[n]+j
        a, b, c = (counts[n,h] for h in (k-1, k, k+1))
        ratios[n,j] = Fraction(b*b, a*c)

n, j = min(ratios, key=ratios.get)
k, r = base[n]+j, ratios[n,j]
triple = [counts[n,h] for h in (k-1,k,k+1)]
print("primes, CRT bits, 384! bits:", num_primes, M.bit_length(), fac[N].bit_length())
print("strict / equal / failed:",
      *(sum(test(x) for x in ratios.values()) for test in
        (lambda x: x > 1, lambda x: x == 1, lambda x: x < 1)))
print("minimizers (n,j):", [key for key, x in ratios.items() if x == r], "k:", k)
print("floor(10^15 * minimum ratio):", 10**15*r.numerator//r.denominator)
print("minimum triple (left, center, right):", *triple, sep="\n")
print("SHA256 of comma-separated decimal triple:",
      sha256(",".join(map(str,triple)).encode("ascii")).hexdigest())
print("j, minimizing n, floor(10^9 * ratio):")
for j in range(1,9):
    u = min(sizes, key=lambda n: ratios[n,j])
    print(j, u, (10**9*ratios[u,j])//1)
print("sizes with strictly decreasing ratio from j=1 through j=8:",
      sum(all(ratios[n,j] > ratios[n,j+1] for j in range(1,8)) for n in sizes))
print("sample n, floor(10^9 * row minimum):",
      [(u, (10**9*min(ratios[u,j] for j in range(1,9)))//1)
       for u in (51,100,200,300,384)])
```
