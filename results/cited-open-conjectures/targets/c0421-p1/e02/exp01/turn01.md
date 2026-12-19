```python
from fractions import Fraction
from collections import Counter
import numpy as np
from sympy import primerange

def count_prime(p):
    m = (p - 1) // 2
    nr = np.ones(p, dtype=bool)
    x = np.arange(1, m + 1, dtype=np.int64)
    nr[x*x % p] = False
    nr[0] = False
    c = np.flatnonzero(nr).astype(np.int64)
    assert len(c) == m

    prev = np.ones(m, dtype=np.int64)
    curr = prev.copy()
    k = np.zeros(m, dtype=np.int32)
    rows = [0, 0]
    for r in range(1, m):
        inv = pow(r + 1, -1, p)
        a, b = (2*r + 1)*inv % p, -r*inv % p
        nxt = ((a*c*curr if r & 1 else a*curr) + b*prev) % p
        zero = nxt == 0
        rows.append(int(np.count_nonzero(zero)))
        k += zero
        prev, curr = curr, nxt

    T = sum(rows)
    H = int(np.count_nonzero(k == 0))
    E = int(np.maximum(k - 1, 0).sum())
    assert T == int(k.sum()) and H == m - T + E
    return (p, m, T, H, E, rows, int(c[k == 0][0]) if H else None)

def scalar_rows(p, c):
    m = (p - 1) // 2
    assert pow(c, m, p) == p-1
    prev = curr = prod = 1
    zeros = []
    for r in range(1, m):
        prev, curr = curr, (((2*r+1)*(c if r & 1 else 1)*curr - r*prev)
                            * pow(r+1, -1, p)) % p
        prod = prod*curr % p
        if not curr:
            zeros.append(r+1)
    return zeros, prod

data = [count_prime(int(p)) for p in primerange(3, 5001)]
rank = sorted(data, key=lambda d: (-Fraction(d[2], d[1]), d[0]))
print("primes, T>=m, H=0:", len(data), sum(d[2]>=d[1] for d in data),
      sum(d[3]==0 for d in data))
print("Ranked by T/m: p m T H repeated_hits; largest (row,hits); survivor (c,product)")
for p,m,T,H,E,rows,c in rank[:15]:
    best = sorted((r for r in range(m+1) if rows[r]), key=lambda r: (-rows[r],r))[:5]
    cert = (c, scalar_rows(p,c)[1]) if c is not None else None
    assert cert is None or cert[1] != 0
    print(p,m,T,H,E, [(r,rows[r]) for r in best], cert)

print("By range: endpoints, count, pooled T/m, pooled H/m, top three (p,T,m,H)")
for lo,hi in [(2,100),(100,500),(500,1000),(1000,2500),(2500,5000)]:
    group = [d for d in rank if lo < d[0] <= hi]
    den = sum(d[1] for d in group)
    print(lo, hi, len(group), Fraction(sum(d[2] for d in group),den),
          Fraction(sum(d[3] for d in group),den),
          [(d[0],d[2],d[1],d[3]) for d in group[:3]])
print("Top 30 p>100 mod 24:", sorted(Counter(d[0]%24 for d in
      [e for e in rank if e[0]>100][:30]).items()))
print("Smallest survivor fractions (p,H,m,T):",
      [(d[0],d[3],d[1],d[2]) for d in
       sorted(data,key=lambda d: Fraction(d[3],d[1]))[:5]])

for p,m,T,H,E,rows,c in data:
    if T >= m:
        print("Stronger-hypothesis exception:", p, m, T, H, E)
        if p <= 150 or H == 0:
            hits = [(x,scalar_rows(p,x)[0]) for x in range(1,p) if pow(x,m,p)==p-1]
            print("Nonresidue -> vanishing rows:", hits)
```
