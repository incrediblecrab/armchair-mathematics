```python
from math import comb, factorial, prod
from fractions import Fraction
from itertools import permutations
from bisect import bisect_left

def exact_div(a, b):
    q, rem = divmod(a, b)
    assert rem == 0
    return q

def U(n, r):
    # Start with the v^r term indexed by j=r; step down to j=0.
    k = n - r
    term = comb(n, r)**2 * factorial(r)
    total = term
    for i in range(r):
        term = -exact_div(term * (r-i) * (2*k+2*i) * (2*k+2*i+1),
                          (i+1) * (2*k+i) * (k+i+1)**2)
        total += term
    return total

def dim(shape):
    # Hook-length formula in shifted row lengths.
    b = [v + len(shape)-1-i for i, v in enumerate(shape)]
    return exact_div(factorial(sum(shape)) *
                     prod(x-y for i, x in enumerate(b) for y in b[i+1:]),
                     prod(factorial(x) for x in b))

def direct_triple(m):
    counts = [0] * (2*m+1)
    for w in permutations(range(2*m)):
        tails = []
        for x in w:
            i = bisect_left(tails, x)
            if i == len(tails):
                tails.append(x)
            else:
                tails[i] = x
        counts[len(tails)] += 1
    return tuple(counts[m-2:m+1])

def curvature_interval(n, D, neighbor_product):
    # n*C = 2*n*atanh(z); rational bounds, rounded out in units of 10^-8.
    scale = 10**20
    t = scale*D // (2*neighbor_product+D)
    lo, hi = Fraction(t, scale), Fraction(t+1, scale)
    def partial(z):
        return sum(z**i/i for i in range(1, 16, 2))
    lower = 2*n*partial(lo)
    upper = 2*n*(partial(hi) + hi**17/(17*(1-hi**2)))
    return int(10**8*lower), -((-10**8*upper)//1)

samples = sorted(set(range(3, 129)) | {256, 512, 1024, 2048, 4096})
print("m=2 endpoint, direct triple:", direct_triple(2))
bad, raw_bad, mixed_bad = [], [], []
for m in samples:
    n, k = 2*m, m-1
    high, mid, low = (U(n, r) for r in (m, m+1, m+2))
    q = (comb(n, m)//(m+1))**2
    assert q == dim((m, m))**2
    assert q*m*m*factorial(m+1) == comb(n, k)**2*factorial(m+1)
    shapes = [(m+1,m-1), (m,m-1,1), (m-1,m-1,2), (m-1,m-1,1,1)]
    s = sum(dim(shape)**2 for shape in shapes)
    a, b, c = low-s, mid-q, high
    assert min(a, b, c) > 0
    if m in (3, 4):
        assert (a, b, c) == direct_triple(m)
    D = b*b-a*c
    if D <= 0:
        bad.append(m)
        print("nonpositive corrected D:", n, k, a, b, c, D)
    if mid*mid-low*high <= 0:
        raw_bad.append(m)
    if b*b-low*high <= 0:
        mixed_bad.append(m)
    if m in (3, 26):
        print("m, lower/central corrections, exact triple, D:",
              m, (s, q), (a, b, c), D)
        print("raw D, central-only-corrected D:", mid*mid-low*high, b*b-low*high)
    if m in (26, 65, 128, 512, 2048, 4096) and D > 0:
        print("m, enclosing integers for 10^8*n*C:", m, curvature_interval(n, D, a*c))
print("tested m=3..128 and 256,512,1024,2048,4096; nonpositive m lists:")
print("fully corrected:", bad, "uncorrected:", raw_bad, "central-only corrected:", mixed_bad)
```
