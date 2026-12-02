```python
from math import comb
from fractions import Fraction
from sympy import Matrix, diag, eye

def hyperplanes(a, b):
    return {8: a, 7: b, 5: comb(24, 5) - 56*a - 21*b}

def subflags(m, mask):
    count = 1
    for r in range(4, 0, -1):
        if mask & (1 << (r-1)):
            count *= comb(m, r)
            m = r
    return count

def gamma(a, b):
    hp = hyperplanes(a, b)
    h = [sum(n*subflags(m, s) for m, n in hp.items()) if s & 16
         else subflags(24, s) for s in range(32)]
    for bit in (1, 2, 4, 8, 16):
        for s in range(32):
            if s & bit:
                h[s] -= h[s ^ bit]
    g = [0, 0, 0]
    for s in range(16):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[31 ^ s]  # Theorem 4.9
    return tuple(g)

def check_definitions(a, b, g):
    hp = hyperplanes(a, b)
    types = ([(r, r) for r in range(5)] +
             [(5, m) for m, n in hp.items() if n] + [(6, 24)])
    n = len(types)
    Z = eye(n)
    # Column j sums over lower flats of each type in a fixed flat of type j.
    for j, (rj, mj) in enumerate(types):
        for i, (ri, mi) in enumerate(types[:j]):
            if ri < rj:
                Z[i, j] = comb(mj, ri) if ri < 5 else hp[mi]
    D = diag(*[(-1)**r for r, m in types])
    for x in range(2, 8):  # six evaluations determine a degree-at-most-five polynomial
        Zrev = Matrix(n, n, lambda i, j:
                      Z[i, j]*x**(types[j][0]-types[i][0]) if Z[i, j] else 0)
        kappa = D * Zrev.inv() * Z * D
        H = (x-1) * (x*eye(n)-kappa).inv()
        assert H[0, n-1] == sum(c*x**i*(1+x)**(5-2*i) for i, c in enumerate(g))

base, ga, gb = (gamma(*p) for p in ((0, 0), (1, 0), (0, 1)))
da = tuple(u-v for u, v in zip(ga, base))
db = tuple(u-v for u, v in zip(gb, base))
for a, b, g in ((0, 0, base), (1, 0, ga), (0, 1, gb)):
    check_definitions(a, b, g)
print("gamma base, intact increment, shrunken increment:", base, da, db)

def coefficients(a, b):
    return tuple(c+a*u+b*v for c, u, v in zip(base, da, db))

best, winners, count = None, [], 0
for a in range(760):
    for b in range(760-a):
        A, B, C = coefficients(a, b)
        assert min(A, B, C) > 0
        ratio = Fraction(B*B, A*C)
        if best is None or ratio < best:
            best, winners = ratio, [(a, b)]
        elif ratio == best:
            winners.append((a, b))
        count += 1

print("pairs, minimum ratio, all minimizing pairs:", count, best, winners)
for a, b in winners:
    A, B, C = coefficients(a, b)
    print("minimizer gamma and discriminant:", (A, B, C), B*B-4*A*C)
for p in ((0, 0), (759, 0), (0, 759)):
    A, B, C = coefficients(*p)
    print("vertex, 16*Gamma(-1/4):", p, 16*A-4*B+C)
```
