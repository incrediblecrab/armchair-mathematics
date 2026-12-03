```python
from math import factorial, prod, comb
from fractions import Fraction
from functools import lru_cache

def partitions(n, cap):
    if n == 0:
        yield ()
    for h in range(min(n, cap), 0, -1):
        for tail in partitions(n-h, h):
            yield (h,) + tail

def row(n):
    p = [0] * (n+1)
    for lam in partitions(n, n):
        x = [v + len(lam)-1-i for i, v in enumerate(lam)]
        num = factorial(n) * prod(a-b for i,a in enumerate(x) for b in x[i+1:])
        f, rem = divmod(num, prod(map(factorial, x)))
        assert rem == 0
        p[lam[0]] += f*f
    assert sum(p) == factorial(n)
    return p

P = {n: row(n) for n in range(2, 9)}
fac = lru_cache(maxsize=4096)(factorial)

def base_test(m, J, neg, n):
    q, r = divmod(n, J)
    assert q >= 1
    x = [q + (i < r) + J-1-i for i in range(J)]
    # Vandermonde for the balanced shape: baseline times binom(J,r).
    vand = prod(fac(i) for i in range(1, J)) * comb(J, r)
    f, rem = divmod(fac(n)*vand, prod(fac(a) for a in x))
    assert rem == 0
    dominates = (J-1)*f*f > sum(c*j**(2*n) for j,c in neg)
    # Under n -> n+J each x_i increases by 1. In reverse row order
    # the ratio factors are (J*q+r+t)/(q+t+delta), 1 <= t <= J.
    # Each is nondecreasing in q since (J-1)*t+J*delta >= r.
    persists = prod(range(n+1,n+J+1)) >= max(j for j,c in neg)**J * prod(a+1 for a in x)
    return dominates and persists

for m in range(3, 9):
    b = P[m-1]
    L = [0] + [P[m][i]-b[i-1] for i in range(1, m+1)]
    assert L[m] == 0
    ratio = max(Fraction(L[i],b[i]) for i in range(1,m))
    H = m-1 + (-(-ratio.numerator // ratio.denominator))
    cuts = []
    for d in range(3,H):
        J = d-1
        neg = [(d-i,L[i]-(d-i)*b[i]) for i in range(2,m)
               if d-i >= 1 and L[i] > (d-i)*b[i]]
        if not neg:
            cuts.append(m)
            continue
        starts = []
        for r in range(J):
            q0 = max(1, (m-r+J-1)//J)
            lo, hi = q0-1, q0
            while not base_test(m,J,neg,J*hi+r):
                lo, hi = hi, 2*hi
            while hi-lo > 1:
                mid = (hi+lo)//2
                if base_test(m,J,neg,J*mid+r):
                    hi = mid
                else:
                    lo = mid
            starts.append(J*hi+r)
        cuts.append(max(m, max(starts)-J+1))
    print("m",m,"L/b max",ratio,"high degree starts",H,
          "tail cutoffs by d=3,...,H-1",cuts,
          "uncovered triples with n>300",sum(max(0,N-301) for N in cuts))
```
