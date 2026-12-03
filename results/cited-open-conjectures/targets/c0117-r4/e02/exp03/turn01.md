```python
from dataclasses import dataclass
from fractions import Fraction
from math import comb, factorial, isqrt, prod

cases = [(d, m, 2*d, d + 2*m*(1 + isqrt(d-1)))
         for d in range(20, 33) for m in (d//2, 3*d//4)]
R = 1 + max(hi for d, m, lo, hi in cases)

def partitions(s, cap):
    if s == 0:
        yield ()
    else:
        for a in range(min(s, cap), 0, -1):
            for tail in partitions(s-a, a):
                yield (a,) + tail

short = {}
H = []
dims = {(): 1}
for j in range(33):
    if j:
        prev = dims
        dims = {}
        for mu in partitions(j, j):
            f = 0
            for i, a in enumerate(mu):
                if i+1 == len(mu) or a > mu[i+1]:
                    parent = mu[:i] + ((a-1,) if a > 1 else ()) + mu[i+1:]
                    f += prev[parent]
            dims[mu] = f

    row = [0]*(j+1)
    for mu, f in dims.items():
        row[j - (mu[0] if mu else 0)] += f*f
    assert sum(row) == factorial(j)
    assert sum(row[max(0, j-2):]) == comb(2*j, j)//(j+1)
    short[j] = row

    # Last grid point is withheld as a direct check on extrapolation.
    grid = range(2*j, 4*j+2)
    samples = [0]*len(grid)
    falling = [[factorial(r)//factorial(r-e) for r in grid]
               for e in range(j+1)]
    for mu, f in dims.items():
        den = factorial(j)//f
        offsets = tuple(j+a-i for i, a in enumerate(mu, 1))
        fall = falling[j-len(mu)]
        for q, r in enumerate(grid):
            num = fall[q] * prod(r-c for c in offsets)
            dim, rem = divmod(num, den)
            assert rem == 0
            samples[q] += dim*dim

    h = [None]*(R+1)
    layer = samples[:-1]
    h[2*j:4*j+1] = layer
    tails = []
    while layer:
        tails.append(layer[-1])
        layer = [b-a for a, b in zip(layer, layer[1:])]
    for r in range(4*j+1, R+1):
        for k in range(len(tails)-2, -1, -1):
            tails[k] += tails[k+1]
        h[r] = tails[0]
    assert h[4*j+1] == samples[-1]
    H.append(h)

for r, row in short.items():
    for j in range(r//2 + 1):
        assert H[j][r] == row[j]

@dataclass(frozen=True)
class Point:
    d: int
    m: int
    n: int
    A: int
    B: int
    T0: int
    T1: int

    @property
    def margin(self):
        return Fraction(self.A-self.B, self.B)

    @property
    def share(self):
        return Fraction(self.T0+self.T1, self.B)

def ppm(x):
    return (10**6*x.numerator)//x.denominator

def certificate(label, p):
    print(label, "(d,m,n,t) =", (p.d, p.m, p.n, p.m+p.n-p.d))
    print(" A =", p.A, "B =", p.B)
    print(" D/B =", p.margin, "; (T0+T1)/B =", p.share)

points, crossings = [], []
decreasing = end_min = strict_flips = exact_ties = 0
print("d m | crossover endpoints (n, floor(1e6*share), floor(1e6*D/B))"
      " | scan minimum (n, floor(1e6*D/B))")
for d, m, lo, hi in cases:
    rows = []
    for n in range(lo, hi+1):
        B = sum(c*H[d-j][n] for j, c in enumerate(short[m]))
        A = sum(c*H[d-j][n+1] for j, c in enumerate(short[m-1]))
        T0 = H[d][n]
        T1 = (m-1)**2 * H[d-1][n]
        assert B >= T0+T1 > 0
        rows.append(Point(d, m, n, A, B, T0, T1))
    ids = set()
    for i, p in enumerate(rows):
        gap = p.T0-p.T1
        if gap == 0:
            ids.add(i)
            exact_ties += 1
        if i and gap*(rows[i-1].T0-rows[i-1].T1) < 0:
            ids.update((i-1, i))
            strict_flips += 1
    cross = [rows[i] for i in sorted(ids)]
    best = min(rows, key=lambda p: p.margin)
    end_min += best.n == hi
    decreasing += all(a.margin > b.margin for a, b in zip(rows, rows[1:]))
    print(d, m, "|", [(p.n, ppm(p.share), ppm(p.margin)) for p in cross],
          "|", (best.n, ppm(best.margin)))
    crossings.extend(cross)
    points.extend(rows)

negative = [p for p in points if p.A < p.B]
print("scan size, positive, zero, negative:", len(points),
      sum(p.A > p.B for p in points), sum(p.A == p.B for p in points), len(negative))
print("strict flips, exact ties, distinct crossover endpoints:", strict_flips,
      exact_ties, len(crossings))
print("pairs with strict D/B decrease throughout, pairs minimized at upper endpoint:",
      decreasing, end_min, "of", len(cases))
certificate("minimum D/B over scan", min(points, key=lambda p: p.margin))
if crossings:
    certificate("minimum D/B at a crossover endpoint",
                min(crossings, key=lambda p: p.margin))
    for label, fn in (("minimum", min), ("maximum", max)):
        p = fn(crossings, key=lambda p: p.share)
        print(label, "crossover share:", (p.d, p.m, p.n), p.share)
for p in negative[:3]:
    certificate("COUNTEREXAMPLE", p)
```
