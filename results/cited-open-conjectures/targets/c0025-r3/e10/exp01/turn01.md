```python
from math import isqrt, factorial
from fractions import Fraction
from itertools import groupby

N, D = 10**6 - 1, 10**12
prime = bytearray(b"\1") * (N + 1)
prime[:2] = b"\0\0"
for p in range(2, isqrt(N) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((N - p*p)//p + 1)

# All entries are integers. Round S down/up separately and the collision cost up.
ds, dc, dt = ([0] * (N + 2) for _ in range(3))
for p in range(3, (N - 2)//2 + 1):
    if not prime[p]:
        continue
    a, b = 2*p + 2, min(N + 1, p*p)
    if a >= b:
        continue
    ds[a] += D//p
    ds[b] -= D//p
    dc[a] += 1
    dc[b] -= 1
    total = 0
    for k in range(1, (b - 1)//p + 1):
        den = k*p*p
        term = (D + den - 1)//den
        dt[max(a, k*p)] += term
        total += term
    dt[b] -= total

s = c = t = 0
bad = []
minpass = None
mins = {}
for n in range(5, N + 1):
    s += ds[n]
    c += dc[n]
    t += dt[n]
    # Lower bound with common denominator 2 D^2.
    v = 2*D*(s - 2*t) - (s + c)**2
    if 325*v <= 89*2*D*D:
        bad.append(n)
    elif minpass is None or v < minpass[0]:
        minpass = (v, n)
    if n >= 1000:
        k = len(str(n)) - 1
        if k not in mins or v < mins[k][0]:
            mins[k] = (v, n)
print("Finite Bonferroni: failures (#, inclusive runs):", len(bad),
      [(g[0], g[-1]) for _, it in groupby(enumerate(bad), lambda x:x[1]-x[0])
       for g in [[v for _, v in it]]])
print("Minimum passing certified bound and degree:",
      Fraction(minpass[0], 2*D**2), minpass[1])
print("By decade (degree, lower bound rounded down to millionths):",
      [(n, v//(2*D**2//10**6)) for v,n in mins.values()])

def exact_types(n):
    f = factorial(n)
    even = good = nt = ng = 0
    def visit(left, top, z, parity, parts):
        nonlocal even, good, nt, ng
        if left == 0:
            if parity == 0:
                nt += 1
                even += f//z
                if any(p <= n-3 and prime[p] and m == 1
                       and not any(q != p and q % p == 0 for q,_ in parts)
                       for p,m in parts):
                    ng += 1
                    good += f//z
            return
        for j in range(1, min(top, left) + 1):
            zz = z
            for m in range(1, left//j + 1):
                zz *= m*j
                visit(left-m*j, j-1, zz, parity ^ ((m*(j-1)) % 2), parts+[(j,m)])
    visit(n, n, 1, 0, [])
    assert even == f//2
    return ng, nt, Fraction(good, even)

print("Exact all-prime sieve (n, qualifying types, even types, proportion):")
results = [(n, *exact_types(n)) for n in range(5, 33)]
for row in results:
    if row[0] <= 15 or row[-1] <= Fraction(89,325):
        print(*row)
print("Minimum passing exact sieve through 32:",
      min((v,n) for n,ng,nt,v in results if v > Fraction(89,325)))
```
