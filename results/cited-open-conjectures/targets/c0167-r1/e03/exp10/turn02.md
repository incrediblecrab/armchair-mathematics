```python
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb

# Finite part of a sharp-gap test: h < 15 and k < 4h.
# Lower-bound each Randic summand by 2/(d+e), with exact arithmetic.
def harmonic_sum(a, b, ell):
    h, k = a+b, a+b+ell+1
    d, c, i, u, v = k-1, k+h-2, k+a-1, 2*h-2, h+a-1
    groups = [(2, [(k,1),(d,ell),(c,a),(i,b)]),
              (1, [(k,2)]),
              (2*a, [(c,1),(u,a-1),(v,b)]),
              (2*b, [(i,1),(v,a)])]
    total = F(0)
    for copies, g in groups:
        for j,t in combinations_with_replacement(range(len(g)), 2):
            D,n = g[j]
            E,m = g[t]
            pairs = comb(n,2) if j == t else n*m
            total += F(2*copies*pairs, D+E)
    return total

def above_perron(x, a, b, ell):
    h, k = a+b, a+b+ell+1
    L, U, V = x-1, x-(h+a-1), x-(a+1)
    D = U*V-a*b
    return (L > 0 and U > 0 and D > 0 and
            ((x-k)*L-ell)*D > L*(a*V+b*U+2*a*b))

bad = []
weakest = None
tested = 0
for h in range(4,15):
    for a in range(2,h-1):
        b = h-a
        for ell in range(1,3*h-1):
            t = (a,b,ell)
            B = harmonic_sum(*t)
            tested += 1
            if not above_perron(B+1-F(7,2), *t):
                bad.append(t)
            # Locate the least harmonic lower-bound gap to 1/1000.
            lo, hi = 0, 1000*(B.numerator//B.denominator+2)
            while hi-lo > 1:
                mid = (hi+lo)//2
                if above_perron(B+1-F(mid,1000), *t):
                    lo = mid
                else:
                    hi = mid
            if weakest is None or lo < weakest[0]:
                weakest = (lo, t, B)
print("finite tuples:", tested, "failed 7/2:", len(bad), bad[:10])
print("least harmonic gap, floored in thousandths; tuple; harmonic sum:", weakest)
```
