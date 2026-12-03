```python
from math import comb, factorial, prod, lcm
from fractions import Fraction
import numpy as np
import sympy as sp

families = [(a, b) for a in range(3) for b in range(3)]
samples = {ab: {} for ab in families}

def filling_counts(m, kmax):
    mu = (m+5, m+4, 2, 0, 0, 0)
    upper = (m+11, m+7, m+5, 5, 2, 1)
    dims = tuple(u-v+1 for u, v in zip(upper, mu))
    coord = np.ogrid[tuple(slice(v, u+1) for v, u in zip(mu, upper))]
    valid = np.ones(dims, dtype=bool)
    for u, v in zip(coord, coord[1:]):
        valid &= (u > v) | (v == 0)
    ends = {(a,b): (4+a, 3, m+3, 3+b, 2, 1)
            for a,b in families if m >= b+1}
    counts = {ab: [0] for ab in ends}
    values = np.zeros(dims, dtype=object)
    values[(0,)*6] = 1
    for k in range(1, kmax+1):
        # Sum over all componentwise smaller previous sublevel diagrams.
        for axis in range(6):
            np.cumsum(values, axis=axis, out=values)
        values[~valid] = 0
        for ab, end in ends.items():
            counts[ab].append(int(values[end]))
    return counts

def scaled_slope(counts, h, r):
    D = prod(range(h+1, h+r+1))
    terms = []
    for k in range(1, r+2):
        denom = comb(h+k-1, k-1)
        assert D % denom == 0
        terms.append((-1)**(k-1) * comb(r+1,k) * (D//denom) * counts[k])
    return sum(terms)

def direct_slope(counts, d):
    # Independent extraction, using the whole order polynomial, not its quotient.
    row = counts[:d+1]
    result = Fraction(0)
    for j in range(1, d+1):
        row = [v-u for u,v in zip(row, row[1:])]
        result += Fraction((-1)**(j-1)*row[0], j)
    return result

for m in [*range(1,22), 37]:
    h = m+3
    kmax = h+17 if m <= 3 else 18
    counts = filling_counts(m, kmax)
    for (a,b), c in counts.items():
        r = 13+a+b
        N = scaled_slope(c, h, r)
        samples[a,b][m] = N
        if m == b+1:
            slope = Fraction(N, h*prod(range(h+1, h+r+1)))
            assert slope == direct_slope(c, h+r)
            print("base", (a,b), "m", m, "Omega(1..3)", c[1:4],
                  "slope", slope, flush=True)

x = sp.symbols("m")
for a,b in families:
    r, start = 13+a+b, b+1
    vals = samples[a,b]
    row = [vals[start+j] for j in range(r+1)]
    newton = []
    while row:
        newton.append(row[0])
        row = [v-u for u,v in zip(row,row[1:])]
    assert all(sum(c*comb(m-start,j) for j,c in enumerate(newton)) == n
               for m,n in vals.items())
    P = sp.Poly(sum(sp.Rational(c,factorial(j)) *
                    prod(x-start-i for i in range(j))
                    for j,c in enumerate(newton) if c), x)
    slope_expr = sp.factor(sp.cancel(P.as_expr() / prod(x+3+i for i in range(r+1))))
    intervals = P.intervals(eps=sp.Rational(1,4))
    legal_roots = [((lo,hi), mult) for (lo,hi),mult in intervals if hi >= start]
    probes = {start}
    for (lo,hi), _ in legal_roots:
        probes.update(range(max(start,int(sp.floor(lo))-1), int(sp.ceiling(hi))+2))
    negative = [m for m in sorted(probes) if P.eval(m) < 0]
    print("family", (a,b), "degree N", P.degree(),
          "Newton signs", ''.join('+' if c>0 else '-' if c<0 else '0' for c in newton),
          "real roots near/on legal ray", legal_roots, flush=True)
    print("slope =", slope_expr, flush=True)
    if negative:
        m = negative[0]
        print("NEGATIVE", "lambda", (m+9+a,m+7,m+5,3+b,2,1),
              "mu", (m+5,m+4,2), "m", m, "slope", slope_expr.subs(x,m), flush=True)
```
