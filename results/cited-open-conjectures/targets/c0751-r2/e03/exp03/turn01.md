```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import sympy as sp

I = (3, 4, 5, 7, 8, 10, 11, 12)
R = (1, 2, 3, 6)

def heights(t):
    return sorted({0, 7*t} | {7*j+r for j in range(t) for r in R})

# Exact autocorrelation of one block, multiplied by X^7 to clear negative powers.
block = (0, 1, 2, 3, 6, 7)
rev = sum(1 << (7-j) for j in block)
product = 0
for j in block:
    product ^= rev << j
print("GF(2) block times reversed block: exponents",
      [j for j in range(15) if (product >> j) & 1])
print("Within-block residue differences:", sorted({a-b for a in R for b in R}))

for t in range(1, 257):
    H = 7*t
    mask = sum(1 << h for h in heights(t))
    counts = [(mask & (mask >> d)).bit_count() for d in range(1, H+1)]
    assert min(counts) > 0
    assert [d for d, c in enumerate(counts, 1) if c % 2] == [H]
print("All positive differences occur; only the diameter has odd overlap: t=1..256")

# In Q(w), w=exp(2*pi*i/52), compute L_i=2*(x_i+y_i) exactly.
w = sp.symbols("w")
phi = sp.Poly(sp.cyclotomic_poly(52, w), w, domain=sp.ZZ)
def power(k):
    return sp.Poly(w**(k % 52), w, domain=sp.ZZ)

L = {}
for i in I:
    a, b = power(4*i), power(-4*i)
    f = (a+b-power(13)*(a-b)).rem(phi)
    L[i] = tuple(int(f.nth(j)) for j in range(phi.degree()))
M = sp.Matrix.hstack(*(sp.Matrix(L[i]) for i in I))
rows = M.T.rref()[1]
assert len(rows) == 8
print("Independence certificate for L_i: basis exponents", rows,
      "minor determinant", M.extract(rows, range(8)).det())

# For normal u=(2H,2H,L_3-L_10), enumerate the actual dot products.
delta = tuple(a-b for a, b in zip(L[3], L[10]))
print("t, N, oblique directions, odd line counts, m_S(u), repeated dot-product fibers:")
for t in (1, 2, 4, 8):
    H = 7*t
    T = heights(t)
    pts = [(i, h) for i in I for h in T]
    N = len(pts)
    levels = defaultdict(list)
    for i, h in pts:
        levels[tuple(H*a+h*b for a, b in zip(L[i], delta))].append((i, h))
    repeated = [fiber for fiber in levels.values() if len(fiber) > 1]
    assert repeated == [[(3, 0), (10, H)]]

    # The planar sites zeta^i are Q-linearly independent: a relation would
    # be a degree <=12 multiple of Phi_13 with zero constant term.
    # Encode these basis vectors by powers of B. In direction and line
    # equality tests after cross-multiplication, coefficients have magnitude
    # <=2H<B, so reduction modulo B successively detects equality exactly.
    B = 4*H+1
    Z = {i: B**k for k, i in enumerate(I)}
    P = [(Z[i], h) for i, h in pts]
    directions = {Fraction(b-a, k-h) for (a, h), (b, k) in combinations(P, 2)
                  if a != b and h != k}
    histogram = Counter()
    for slope in directions:
        num, den = slope.as_integer_ratio()
        histogram[len({den*a-num*h for a, h in P})] += 1
    predicted = Counter()
    Tset = set(T)
    for d in range(1, H+1):
        predicted[N-sum(h+d in Tset for h in T)] += 56
    assert histogram == predicted
    odd = sum(c for n, c in histogram.items() if n % 2)
    print(t, N, len(directions), odd, len(levels), repeated)
```
