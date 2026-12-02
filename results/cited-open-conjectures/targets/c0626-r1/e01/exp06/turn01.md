```python
from collections import defaultdict
from functools import lru_cache
from math import comb
import sympy as sp

n = 32
r = (2*n - 1)//3

@lru_cache(None)
def axis_steps(d):
    return [(x, y, comb(3, x)*comb(3, y))
            for x in range(4) for y in range(4) if (x-y) % 4 == d]

def extend(dp, d):
    out = defaultdict(int)
    for (X, Y), count in dp.items():
        for x, y, mult in axis_steps(d):
            out[X+x, Y+y] += count*mult
    return out

@lru_cache(None)
def first_block(s, d):
    return extend(first_block(s-1, d), d) if s else {(0, 0): 1}

# P = X+B. The length equation fixes Y+C = 3n-A-P.
allowed_P = {
    A: [P for P in range(3*n-A+1)
        if ((n//2)*A + (n//4)*P + 3*n-A-P) % n == 0]
    for A in range(n)
}
results = []
for s in range(1, r):
    tables = {}
    for d in range(4):
        for e in range(4):
            dp = first_block(s, d)
            for _ in range(r-s):
                dp = extend(dp, e)
            tables[d, e] = dp
    for h in range(n//4):
        amax, bmax, cmax = 4*h+2, n-1-4*h, n-1
        branches = defaultdict(int)
        for A in range(amax+1):
            for B in range(bmax+1):
                ab = comb(amax, A)*comb(bmax, B)
                for C in range(cmax+1):
                    dp = tables[(-2*A-B) % 4, (-2*A+C) % 4]
                    ways = sum(dp.get((P-B, 3*n-A-P-C), 0) for P in allowed_P[A])
                    if ways:
                        branches[A%4, B%4, C%4] += ab*comb(cmax, C)*ways
        results.append((sum(branches.values()), s, h))
        assert branches[1, 1, 3] > 0
print("n=32: instances, instances with N96=0:", len(results), sum(z == 0 for z,s,h in results))
print("min and max (exact indexed N96, first block size, h):", min(results), max(results))

# Verify a single selection template symbolically. Every admissible exponent
# is 32 mod 96 (start at 32; multiplying by 4 preserves this residue).
m = sp.symbols("m", integer=True, nonnegative=True)
n = 96*m + 32
r = (2*n-1)/3
A, B, C = 1, 1, n/2+3
sites = [(0, 3, (n-2)/6), (2, 1, n/4+2), (3, 2, n/4-2)]
X = sum(x*k for x,y,k in sites)
Y = sum(y*k for x,y,k in sites)
assert sp.expand(sum(k for x,y,k in sites) - r) == 0
assert all(k.is_integer and k.is_nonnegative for x,y,k in sites)
assert (n-1-C).is_nonnegative
for x,y,k in sites:
    assert sp.simplify((x-y+2*A+B)/sp.Integer(4)).is_integer
    assert sp.simplify((x-y+2*A-C)/sp.Integer(4)).is_integer
assert sp.expand(X+Y+A+B+C-3*n) == 0
quotient = sp.cancel(((n/2)*A + (n/4)*(X+B) + Y+C)/n)
assert quotient.is_integer
print("uniform witness (A,B,C):", (A,B,C), "sites (x,y,multiplicity):", sites)
print("X,Y:", X,Y, "last-coordinate sum divided by n:", quotient)
```
