```python
from itertools import product
from collections import Counter
from fractions import Fraction
from math import prod

# Flag counts at ranks selected by a mask on {1,2,3,4}.
def local_type(ranks):
    return int(1 in ranks) + 2 * int(2 in ranks)

projections = []
for mask in range(16):
    ranks = [i + 1 for i in range(4) if mask >> i & 1]
    counts = Counter()
    for left in product(*(range(max(0, r - 3), min(3, r) + 1) for r in ranks)):
        right = tuple(r - l for r, l in zip(ranks, left))
        if tuple(sorted(left)) == left and tuple(sorted(right)) == right:
            counts[local_type(left), local_type(right)] += 1
    projections.append(counts)

def plane(a, b):
    return (1, a + b, a*b + 2, 2*a*b + a + b)

def gamma(a, b, c, d):
    L, R = plane(a, b), plane(c, d)
    f = [sum(n*L[i]*R[j] for (i, j), n in p.items()) for p in projections]
    h = f.copy()
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    # Theorem 4.9: complements of empty, {1}, {2}, {3}, {1,3}.
    return h[15], h[14] + h[13] + h[11], h[10]

# Mixed forward differences at (3,3,3,3) give exact shifted coefficients.
C = [gamma(*(3 + (mask >> i & 1) for i in range(4))) for mask in range(16)]
for bit in (1, 2, 4, 8):
    for mask in range(16):
        if mask & bit:
            C[mask] = tuple(x-y for x, y in zip(C[mask], C[mask ^ bit]))

orbits = {}
for mask, triple in enumerate(C):
    key = tuple(sorted(((mask & 3).bit_count(), (mask >> 2).bit_count())))
    assert orbits.setdefault(key, triple) == triple
print("Shifted monomial coefficients by selected counts in the two pairs (m,A,B):",
      sorted(orbits.items()))

D = Counter()
for i, (m, A, B) in enumerate(C):
    for j, (n, F, K) in enumerate(C):
        exp = tuple(((i >> k) & 1) + ((j >> k) & 1) for k in range(4))
        D[exp] += A*F - 4*m*K
print("Shifted discriminant: #coefficients, min, max, constant, #negative:",
      len(D), min(D.values()), max(D.values()), D[(0,)*4],
      sum(x < 0 for x in D.values()))
print("Shifted coefficients of A-m-B by orbit:",
      [(key, A-m-B) for key, (m,A,B) in sorted(orbits.items())])

grid = (3, 4, 8, 32, 256, 65536)
least = closest = bad = None
negative = zero = positive = 0
for p in product(grid, repeat=4):
    mon = [prod(p[i]-3 for i in range(4) if mask >> i & 1) for mask in range(16)]
    m, A, B = (sum(w*row[k] for w,row in zip(mon,C)) for k in range(3))
    assert (m,A,B) == gamma(*p)
    delta = A*A - 4*m*B
    least = min(least, (delta,p,(m,A,B))) if least else (delta,p,(m,A,B))
    rel = Fraction(delta, A*A)
    closest = min(closest, (rel,p)) if closest else (rel,p)
    negative += delta < 0
    zero += delta == 0
    positive += delta > 0
    if delta < 0 and bad is None:
        bad = (p,m,A,B,delta)
print("Grid discriminant signs (-,0,+):", negative, zero, positive)
print("Minimum discriminant, tuple, gamma:", least)
print("Minimum normalized discriminant D/A^2, tuple:", closest)
print("First candidate:", bad)
```
