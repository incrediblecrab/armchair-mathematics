```python
from fractions import Fraction as F
from math import isqrt, floor, ceil
import sympy as sp

S = 10**32

def cells(a, b, r, s, switched):
    sizes = [a]*4 + [b-r-s, r, s, b]
    joins = {(0, 1), (2, 3), (4, 5), (4, 6), (5, 6)}
    for j, mask in enumerate(({0, 1}, {0, 2}, {0, 3}, {2, 3}), 4):
        for i in range(4):
            if (i in mask) != switched:
                joins.add((i, j))
    keep = [i for i, size in enumerate(sizes) if size]
    return ([sizes[i] for i in keep],
            [(keep.index(i), keep.index(j)) for i, j in sorted(joins)
             if sizes[i] and sizes[j]])

def randic(N, joins):
    d = [v-1 for v in N]
    for i, j in joins:
        d[i] += N[j]
        d[j] += N[i]
    internal = sum(F(v*(v-1), 2*t) for v, t in zip(N, d))
    lo = hi = internal
    for i, j in joins:
        p = d[i]*d[j]
        t = isqrt(S*S // p)
        w = N[i]*N[j]
        lo += F(w*t, S)
        hi += F(w*(t + (t*t*p != S*S)), S)
    return lo, hi

def theta(N, joins):
    # Quotient of A+I. Omitted eigenvalues are zero, while theta_2 >= b.
    Q = sp.diag(*N)
    for i, j in joins:
        Q[i, j], Q[j, i] = N[j], N[i]
    roots = Q.charpoly().as_poly().intervals(eps=sp.Rational(1, 10**15))
    interval = [I for I, multiplicity in roots for _ in range(multiplicity)][-2]
    return tuple(F(int(x.p), int(x.q)) for x in interval)

def enclosure(interval):
    return floor(10**6*interval[0]), ceil(10**6*interval[1])

cases = [(1, b, r, b-r) for b in (4, 32, 256, 4096) for r in (b//2, 1)]
cases += [(1, b, 1, 1) for b in (32, 256, 4096)]
cases += [(3, 32, 16, 16), (3, 32, 1, 31), (8, 256, 7, 3)]

print("All interval endpoints in millionths. theta = lambda_2+1.")
print("(a,b,r,s) | theta | R_seed | R_switch | gap of smaller member")
for a, b, r, s in cases:
    seed = cells(a, b, r, s, False)
    T = theta(*seed)
    U = randic(*seed)
    V = randic(*cells(a, b, r, s, True))
    gap = min(U[0], V[0])-T[1], min(U[1], V[1])-T[0]
    k, h = b+2*a, r+s
    # Test separate bounds suggested by projecting the X block off its
    # constant vector and charging Randić loss to degree deviations.
    assert T[1] < k-F(a*h, k)
    assert min(U[0], V[0]) > k-F(3*a*h, 5*(k-1))
    print((a,b,r,s), *(enclosure(I) for I in (T, U, V, gap)), sep=" | ")
```
