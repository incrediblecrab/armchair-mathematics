```python
from fractions import Fraction
from itertools import permutations
from math import comb

for r in range(5, 9):
    d = (r - 1) // 2
    P = [[0] * (d + 1) for _ in range(r - 1)]
    for w in permutations(range(r - 1)):
        mask = sum((a > b) << i for i, (a, b) in enumerate(zip(w, w[1:])))
        if not (mask & (mask << 1)):
            P[w[0]][mask.bit_count()] += 1

    # Seek signs on every refined polynomial, before choosing any matroid weights.
    def margin(i, z):
        p, q = z.numerator, z.denominator
        return min((-1)**i * sum(c * (-p)**j * q**(d-j) for j, c in enumerate(row))
                   for row in P)

    grid = sorted({Fraction(p, h-p) for h in range(2, 81) for p in range(1, h)},
                  key=lambda z: (z.numerator + z.denominator, z))
    chains = [()]
    for i in range(1, d):
        good = [z for z in grid if margin(i, z) > 0]
        chains = [chain + (z,) for chain in chains for z in good if not chain or chain[-1] < z]
    if chains:
        cuts = min(chains, key=lambda c: (sum(z.numerator + z.denominator for z in c), c))
        print("rank", r, "universal cuts", tuple(str(-z) for z in cuts),
              "min signed cleared values", tuple(margin(i, z) for i, z in enumerate(cuts, 1)))
    else:
        print("rank", r, "no strict common separator tuple of height <= 80")
    print("refined coefficient rows", P)

    # Rebuild the minimum-discriminant grid member at this rank.
    n, h, m = r + 2, r, (1, 2, 2, 3)[r-5]
    def W(s, k):
        return comb(s, r-1) - comb(s-k-1, r-k-2)
    weights = [W(n,k) - W(h,k) - m*W(r,k) for k in range(r-1)]
    g = [sum(a*b for a,b in zip(weights,col)) for col in zip(*P)]
    H = [0]*r
    for j,c in enumerate(g):
        for i in range(r-2*j):
            H[i+j] += c*comb(r-1-2*j,i)
    print("minimum-D parameters", (r,n,h,m), "gamma", g, "H ascending", H)
```
