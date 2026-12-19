```python
from itertools import combinations, islice
from math import gcd, isqrt, prod
from sympy import primerange

# A standalone modular certificate for the first seed with m >= 13.
r, m, w = 4, 16, 1
X, k = m*m*r*r, m-1
ps = tuple(map(int, islice(primerange(X, X+(X+k-1)//k), k)))
assert len(ps) == k
A = prod(p for v, p in enumerate(ps, 1) if (v & w).bit_count() % 2 == 0)
q = prod(ps)
D = q//A
b = (m//2)*(3*(m//2)-1)//2
c = m-1
d = (b-1)//c
d -= 1 - d%2
W = c*d
x, y = (d*D-c*A)//2, (d*D+c*A)//2
a = x*x
assert 0 < x < y and a+q*W == y*y

mods = sorted({p**e for p in map(int, primerange(2, 65))
               for e in range(1, 7) if p**e <= 64})
live = {}
for P in mods:
    qr = {j*j % P for j in range(P)}
    live[P] = sum(1 << n for n in range(1, W) if (a+n*q) % P in qr)
best = None
for size in range(1, 6):
    for group in combinations(mods, size):
        M = prod(group)
        if best is not None and M >= best[0]:
            continue
        if any(gcd(u, v) != 1 for u, v in combinations(group, 2)):
            continue
        mask = (1 << W)-2
        for P in group:
            mask &= live[P]
        if not mask:
            best = (M, group)
assert best
M, group = best
qr = {j*j % M for j in range(M)}
allowed = [n for n in range(W+1) if (a+n*q) % M in qr]
assert allowed == [0, W]
baseline = [n for n in range(W+1) if isqrt(1+24*n)**2 == 1+24*n]
print("primes", ps)
print("A,D,c,d,x,y,q,a,N", A,D,c,d,x,y,q,a,W+1)
print("certificate M,factors,a_mod_M,q_mod_M,allowed", M,group,a%M,q%M,allowed)
print("baseline_indices", baseline)
```
