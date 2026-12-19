```python
from fractions import Fraction
from itertools import combinations
from math import prod
import numpy as np
from sympy import primerange

# An all-prime check on the same triples. Equality of the monic product
# implies prod P_r(x) = x^e (x^(p-1)+1)/2, by evaluation at x=1.
# Its first two derivatives at 1 require sum L=2e-1 and sum L^2=4(e-1),
# where L=r(r+1)=(u^2+4u+3)/4. The first gives sum u^2=7.
for e in range(4):
    t = 2*e - 5
    b = Fraction(t*t - 7, 2)   # elementary symmetric function of degree 2
    d = b / t                  # sum 1/u=t
    s3 = t**3 - 3*t*b + 3*d
    s4 = t**4 - 4*t*t*b + 2*b*b + 4*t*d
    L2 = (s4 + 8*s3 + 22*7 + 24*t + 27) / 16
    print("e,t,b,d, cubic(t), second-derivative obstruction:",
          e, t, b, d, b*t-d, L2 - 4*(e-1))
p = 53
print("roots at p=53, e=0:",
      [u for u in range(p) if (5*u**3+25*u*u+45*u+9) % p == 0])

def monic_row(r, p):
    # Descending coefficients from the Legendre differential equation.
    a = [1]
    for j in range(r//2):
        den = 2*(j+1)*(2*r-2*j-1) % p
        a.append(-a[-1]*(r-2*j)*(r-2*j-1)*pow(den, -1, p) % p)
    return np.array(a, dtype=np.int64)

limit = 50000
first = [0]*4
second = [0]*4
misses = []
covers = []
prime_count = 0
for p in primerange(3, limit+1):
    p = int(p)
    prime_count += 1
    n = (p-1)//2
    if n < 5:
        continue
    inverses = [0, 1] + [0]*(p-2)
    for k in range(2, p):
        inverses[k] = p - (p//k)*inverses[p % k] % p
    inv = np.array(inverses, dtype=np.int64)
    roots = np.full(p, -1, dtype=np.int64)
    k = np.arange(n+1, dtype=np.int64)
    roots[k*k % p] = k
    audit = set()
    for e in range(4):
        t = 2*e-5
        a = np.arange(2, min(n, (p-1+e)//3)+1, dtype=np.int64)
        u = 2*a-1
        s = (t-u) % p
        den = (t-inv[u]) % p
        h = roots[(s*s-4*(s*inv[den] % p)) % p]
        v = (s+h)*inv[2] % p
        w = (s-h)*inv[2] % p
        lo, hi = np.minimum(v,w), np.maximum(v,w)
        keep = (den != 0) & (h > 0) & (lo > u) & ((lo & 1) == 1) & ((hi & 1) == 1)
        a, b, c = a[keep], (lo[keep]+1)//2, (hi[keep]+1)//2
        keep = ((a//2+b//2+c//2) == n) & (((a&1)+(b&1)+(c&1)) == e)
        rows = np.array([a[keep], b[keep], c[keep]])
        first[e] += rows.shape[1]
        if p <= 83:
            audit.update(map(tuple, rows.T.tolist()))
        if not rows.shape[1]:
            continue
        A = (-rows*(rows-1) % p)*inv[(2*(2*rows-1)) % p] % p
        B = (-A*(rows-2)*(rows-3) % p)*inv[(4*(2*rows-3)) % p] % p
        assert np.all(A.sum(axis=0) % p == 0)
        keep = (B.sum(axis=0)+A[0]*A[1]+A[0]*A[2]+A[1]*A[2]) % p == 0
        second[e] += int(keep.sum())
        for triple in rows[:, keep].T.tolist():
            f = np.array([1], dtype=np.int64)
            for r in triple:
                f = np.convolve(f, monic_row(r,p)) % p
            assert len(f) == n+1
            f[0] -= 1
            f[-1] -= 1
            nz = np.flatnonzero(f % p)
            if len(nz):
                j = int(nz[0])
                misses.append((p,triple,j,int(f[j]) % p))
            else:
                covers.append((p,triple))
    if p <= 83:
        brute = {z for z in combinations(range(2,n+1), 3)
                 if sum(r//2 for r in z) == n and
                 sum(int(monic_row(r,p)[1]) for r in z) % p == 0}
        assert audit == brute, (p,audit ^ brute)

print("odd primes tested through", limit, ":", prime_count)
print("triples passing first, by e:", first)
print("triples passing second, by e:", second)
print("full-product misses (p, rows, offset from leading term, difference):",
      len(misses), misses[:40])
print("exact covers:", covers)
```
