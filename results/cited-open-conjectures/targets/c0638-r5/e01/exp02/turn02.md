```python
from math import factorial, isqrt
from fractions import Fraction
from hashlib import sha256
from time import monotonic
import numpy as np
from sympy import prevprime

N, H = 384, 48
L = N + 1
sizes = range(51, N + 1)
base = {n: isqrt(4*n) for n in sizes}
needed = {h: [n for n in sizes if base[n] <= h <= base[n]+9]
          for h in range(1, H+1)}
counts = {(n,h): 0 for h, ns in needed.items() for n in ns}
fac = [factorial(i) for i in range(L)]
start = monotonic()

def reciprocal(a, p):
    g = np.array([pow(int(a[0]), -1, p)], dtype=np.int64)
    while len(g) < L:
        m = len(g)
        v = min(2*m, L)
        err = np.convolve(a[:v], g)[m:v] % p
        g = np.concatenate((g, -np.convolve(g, err)[:v-m] % p))
    return g

# Independent of Toda: condense Gessel's Toeplitz determinant directly.
# A[h,s] = t^(-hs) det[I_{s+i-j}(2t)], a series in z=t^2.
# For s>0 Desnanot-Jacobi has no z shift. At s=0, transposition
# identifies the two off-diagonal minors, each carrying t^(h-1).
M, p, num = 1, 2**27, 0
while M <= fac[N]:
    p = int(prevprime(p))
    assert p > N+H and L*(p-1)**2 < 2**63
    invfac = [0]*(L+H)
    invfac[-1] = pow(factorial(len(invfac)-1), -1, p)
    for i in range(len(invfac)-1, 0, -1):
        invfac[i-1] = i*invfac[i] % p
    invfac = np.array(invfac, dtype=np.int64)
    scale = np.array([(a % p)**2 % p for a in fac], dtype=np.int64)
    invM = pow(M, -1, p)
    old = [invfac[:L]*invfac[s:s+L] % p for s in range(H)]
    older = None  # All empty determinants are one.
    for h in range(2, H+1):
        row = []
        for s in range(H-h+1):
            r = np.convolve(old[s], old[s])[:L].copy()
            if s:
                r -= np.convolve(old[s-1], old[s+1])[:L]
            else:
                r[h-1:] -= np.convolve(old[1], old[1])[:L-h+1]
            r %= p
            if older is not None:
                r = np.convolve(r, reciprocal(older[s], p))[:L] % p
            row.append(r)
        masses = (row[0]-old[0])*scale % p
        assert (row[0][0], masses[h]) == (1, 1)
        for n in needed[h]:
            a = counts[n,h]
            counts[n,h] = a + M*((int(masses[n])-a)*invM % p)
        older, old = old, row
    M *= p
    num += 1
    if num in (1, 32, 64):
        print("completed primes:", num, "seconds:", round(monotonic()-start, 1), flush=True)

assert all(0 < a <= fac[n] for (n,h), a in counts.items())
R = {}
for n in sizes:
    for j in range(1,9):
        k = base[n]+j
        a,b,c = (counts[n,h] for h in (k-1,k,k+1))
        R[n,j] = Fraction(b*b, a*c)
r = min(R.values())
where = [ij for ij in R if R[ij] == r]
n,j = where[0]
k = base[n]+j
triple = [counts[n,h] for h in (k-1,k,k+1)]
digest = sha256(",".join(map(str,triple)).encode("ascii")).hexdigest()
print("independent primes / CRT bits:", num, M.bit_length())
print("strict / equal / failed:", sum(v>1 for v in R.values()),
      sum(v==1 for v in R.values()), sum(v<1 for v in R.values()))
print("minimizers (n,j), k:", where, k)
print("triple SHA256:", digest)
assert digest == "00300b3f02af85350cad911303b7686dbb73e2131d0317c7e9ad0243a211af28"
q, rem = divmod(10**15*r.numerator, r.denominator)
print("floor(10^15 R_min), strictly above lower bound:", q, rem > 0)
print("strictly decreasing across all offsets, number of sizes:",
      sum(all(R[n,j]>R[n,j+1] for j in range(1,8)) for n in sizes))
print("j=8 consecutive-size changes (decrease, equal, increase):")
for jump in (False, True):
    signs = [R[n,8]-R[n-1,8] for n in range(52,N+1)
             if (base[n] != base[n-1]) == jump]
    print("floor jumps" if jump else "same floor",
          sum(s<0 for s in signs), sum(s==0 for s in signs), sum(s>0 for s in signs))
print("n, floor(2 sqrt n), floor(10^12 R[n,8]):",
      [(n,base[n],int(10**12*R[n,8])) for n in (51,379,380,381,382,383,384)])
```
