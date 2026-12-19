```python
from functools import cache
from itertools import product
from math import comb
import numpy as np

N = 45

@cache
def tail(m, k):
    return sum(comb(m, i) for i in range(max(k, 0), m + 1))

@cache
def benchmark(n, p, q):
    # n-p-q is odd: one free bit, two parity-admissible active blocks.
    return max((2 * tail(d, (d+p)//2) * tail(n-1-d, (n-1-d+q)//2), d)
               for d in range(p, n-q, 2))

def med(x, y, z):
    return sorted((x, y, z))[1]

@cache
def profiles(r, s):
    H = np.zeros((2*r+1, 2*s+1), dtype=np.int64)
    for x, i, y, j, z in product(range(2), range(2*r), range(2), range(2*s), range(2)):
        u = med(0, r-x-i, r+s-x-i-y-j)
        v = med(0, j+z-s, i+y+j+z-r-s)
        H[u+r, v+s] += comb(2*r-1, i) * comb(2*s-1, j)
    assert int(H.sum()) == 1 << (2*r+2*s+1)
    return H

@cache
def threshold_rows(a, r):
    ps = range(2 + a % 2, a + 1, 2)
    return np.array([[tail(a, (a+p)//2 + u) for u in range(-r, r+1)]
                     for p in ps], dtype=np.int64)

@cache
def left(a, r, s):
    return threshold_rows(a, r) @ profiles(r, s)

def counts(a, b, r, s):
    # All summands are nonnegative and all intermediate counts are <= 2**N.
    return left(a, r, s) @ threshold_rows(b, s).T

def explicit_count(p, q, a, b, r, s):
    n = a+b+2*r+2*s+1
    P = [(m, (1 << m)-1) for m in (a, a+2*r, a+2*r+2*s)]
    S = [(m, ((1 << m)-1) << (n-m)) for m in (b, b+2*s, b+2*s+2*r)]
    return sum(sum(2*(f & mask).bit_count() >= m+p for m,mask in P) >= 2
               and sum(2*((~f) & mask).bit_count() >= m+q for m,mask in S) >= 2
               for f in range(1 << n))

for p,q,a,b,r,s in [(2,2,2,2,1,1), (3,2,3,4,1,2), (2,3,4,3,2,1)]:
    assert explicit_count(p,q,a,b,r,s) == int(counts(a,b,r,s)[(p-2)//2,(q-2)//2])

seed = int(counts(10,10,1,1)[0,0])
assert (seed, benchmark(25,2,2)[0]) == (4750736, 5030792)
print("seed (size, best product size, active prefix):", seed, benchmark(25,2,2))

tested = ties = wins = 0
best = None
trend = {}
for r in range(1, N//2):
    for s in range(1, N//2):
        private = N-2*r-2*s-1
        for a in range(2, private-1):
            for b in range(2, private-a+1):
                n = a+b+2*r+2*s+1
                M = counts(a,b,r,s)
                for ip,p in enumerate(range(2+a%2, a+1, 2)):
                    for iq,q in enumerate(range(2+b%2, b+1, 2)):
                        f = int(M[ip,iq])
                        B,d = benchmark(n,p,q)
                        rec = (f,B,n,p,q,a,b,r,s,d)
                        tested += 1
                        ties += (f == B)
                        wins += (f > B)
                        if best is None or f*best[1] > best[0]*B:
                            best = rec
                        if p == q == 2 and n in (9,17,25,33,41,45):
                            if n not in trend or f > trend[n][0]:
                                trend[n] = rec

print("tested, ties, wins:", tested, ties, wins)
print("records: (family size, best product size, n,p,q,a,b,r,s, optimal active prefix)")
print("closest by exact ratio:", best)
for n in sorted(trend):
    print("best at fixed n,p=q=2:", trend[n])
```
