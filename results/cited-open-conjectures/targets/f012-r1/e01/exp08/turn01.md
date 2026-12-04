```python
from collections import Counter
from itertools import product
from math import factorial, prod

v = [(1, -1)]
for _ in range(5):
    x, y = v[-1]
    v.append((x-y, x))
for k in range(1, 10):
    closed, interior = [0]*3, [0]*3
    for x, y in product(range(-2*k, 2*k+1), repeat=2):
        slack = [(b[0]-a[0])*(y-k*a[1]) - (b[1]-a[1])*(x-k*a[0])
                 for a, b in zip(v, v[1:]+v[:1])]
        residue = (x+y) % 3
        closed[residue] += min(slack) >= 0
        interior[residue] += min(slack) > 0
    assert closed == [3*k*(k+1)+1, 3*k*k, 3*k*k]
    assert interior == [3*k*(k-1)+1, 3*k*k, 3*k*k]

def partitions(n, lo=1):
    if n == 0:
        yield ()
    for ell in range(lo, n+1):
        for rest in partitions(n-ell, ell):
            yield (ell,) + rest

def scan(r):
    N = 2*r+2
    order = 2*3**r*factorial(r)
    sums = [0]*(N+1)
    mass = neg = 0
    lowest = None
    for part in partitions(r):
        b = len(part)
        perms = factorial(r)//prod(ell**n*factorial(n) for ell, n in Counter(part).items())
        for delta in (1, -1):
            for eta in product((0, 1), repeat=b):  # 1 lumps omega and omega^2
                weight = perms * 3**(r-b) * 2**sum(eta)
                mass += weight
                D = [1, -2, 1]
                a = 0
                for ell, color in zip(part, eta):
                    eps = delta**ell
                    a += (eps == 1 and color == 0)
                    trace = eps * (2 if color == 0 else -1)
                    E = D + [0]*(2*ell)
                    for i, c in enumerate(D):
                        E[i+ell] -= trace*c
                        E[i+2*ell] += c
                    D = E
                extra = 2*int(delta == 1 and a == b)
                I = [0, 0] + [(k-1)*((3*k*(k-1)+1)**a + extra*(3*k*k)**b)
                              for k in range(2, N+1)]
                L = [(k+1)*((3*k*(k+1)+1)**a + extra*(3*k*k)**b)
                     for k in range(N+1)]
                h = [sum(D[j]*L[m-j] for j in range(m+1)) for m in range(N+1)]
                assert h == [sum(D[j]*I[N-m-j] for j in range(N-m+1))
                             for m in range(N+1)]
                if delta == 1 and b == r and a == r:
                    identity = h
                for m, c in enumerate(h):
                    sums[m] += weight*c
                p = h[2*r-1]
                neg += weight*(p < 0)
                lowest = p if lowest is None else min(lowest, p)
    assert mass == order and all(x % order == 0 for x in sums)
    mult = [x//order for x in sums]
    m = 2*r-1
    print("r,m,order,identity,character_sum,trivial,min_trace,negative_elements:",
          r, m, order, identity[m], sums[m], mult[m], lowest, neg)
    print("all-degree failures:", [i for i in range(N+1) if identity[i] and not mult[i]])
    if r in (3, 5):
        print("trivial multiplicities in degrees 0..2r:", mult[:2*r+1])
    if r == 3:
        assert (identity[m], mult[m]) == (62058, 274)

for r in (5, 3, 7, 9):
    scan(r)
```
