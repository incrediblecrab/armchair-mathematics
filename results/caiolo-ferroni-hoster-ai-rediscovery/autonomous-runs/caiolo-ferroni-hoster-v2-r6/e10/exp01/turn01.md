```python
from itertools import product
from math import prod
from fractions import Fraction
import sympy as sp

# Direction codes: -1 is zero, 0..2 are the kernels, 3 is any
# nonspecial line (q-2 choices), and 4 is the full plane.
def containment(q, m):
    dim = {-1: 0, 0: 1, 1: 1, 2: 1, 3: 1, 4: 2}
    wings = [tuple(i for i in range(3) if a & (1 << i)) for a in range(8)]
    def occupancy(i, d):
        return q if i == d else m[i]
    def generated(I, d):
        if d == -1:
            return True
        if d == 4:
            return len(I) >= 2 or any(m[i] >= 2 for i in I)
        return any(occupancy(i, d) >= 2 for i in I)
    types = sorted((len(I) + dim[d], a, d)
                   for a, I in enumerate(wings) for d in dim if generated(I, d))
    ranks = [r for r, a, d in types]
    Z = []
    for t, (r, a, d) in enumerate(types):
        row = [0] * len(types)
        for s, (k, b, e) in enumerate(types[:t+1]):
            if b & ~a:
                continue
            I = wings[b]
            if e == d:
                row[s] = 1
            elif e == -1:
                row[s] = prod(q*m[i] if d == 4 else occupancy(i, d) for i in I)
            elif d == 4:
                row[s] = (q-2 if e == 3 else 1) * prod(m[i] if i == e else q for i in I)
        assert row[t] == 1
        Z.append(row)
    assert types[0] == (0, 0, -1) and types[-1] == (5, 7, 4)
    return ranks, Z

def flag_gamma(ranks, Z):
    chains = [{0: 1}]
    for t in range(1, len(Z)):
        f = {}
        bit = 0 if ranks[t] == 5 else 1 << (ranks[t]-1)
        for s, n in enumerate(Z[t][:t]):
            if n:
                for mask, count in chains[s].items():
                    key = mask | bit
                    f[key] = f.get(key, 0) + n*count
        chains.append(f)
    beta = [chains[-1][i] for i in range(16)]
    for bit in (1, 2, 4, 8):
        for i in range(16):
            if i & bit:
                beta[i] -= beta[i ^ bit]
    return beta[15], beta[14]+beta[13]+beta[11], beta[10]

# Independent inversion of the defining kernel on the same flat counts.
# With upper type indexing rows, convolution is reverse matrix multiplication.
def inversion(r, Z):
    n = len(r)
    mu = [[0]*n for _ in r]
    for i in range(n):
        mu[i][i] = 1
        for j in range(i):
            mu[i][j] = -sum(Z[i][k]*mu[k][j] for k in range(j, i))
    def eval_at(x):
        h = [1]
        for i in range(1, n):
            value = 0
            for j in range(i):
                if not Z[i][j]:
                    continue
                rev = sum(Z[i][k]*mu[k][j]*x**(r[k]-r[j])
                          for k in range(j, i+1) if mu[k][j] and Z[i][k])
                reduced, rem = divmod((-1)**(r[i]-r[j])*rev, x-1)
                assert rem == 0
                value += reduced*h[j]
            h.append(value)
        return h[-1]
    X = sp.Symbol('x')
    return sp.Poly(sp.interpolate([(x, eval_at(x)) for x in (-2, -1, 0, 2, 3)], X), X)

for q in (5, 17, 61, 257):
    widths = sorted({1, 2, (q-1)//4, (q+1)//2, q-1, q})
    best = None
    tied = []
    by_ones = {}
    below = [0, 0]
    candidates = []
    for m in product(widths, repeat=3):
        data = containment(q, m)
        A, B, C = flag_gamma(*data)
        assert min(A,B,C) > 0
        num, den = B*B, 4*A*C
        below[0] += num < 2*den
        below[1] += num < den
        if num < den:
            candidates.append(m)
        R = Fraction(num, den)
        z = m.count(1)
        if z not in by_ones or R < by_ones[z][0]:
            by_ones[z] = (R, m)
        if best is None or num*best[1] < best[0]*den:
            best, tied = (num, den), [m]
        elif num*best[1] == best[0]*den:
            tied.append(m)
    print("q", q, "ordered cases", len(widths)**3, "below 2 and 1", below,
          "minimum", Fraction(*best), "minimizers", tied)
    print("minima by number of width-one wings:",
          [(z, m, round(float(R), 8)) for z, (R, m) in sorted(by_ones.items())])
    for m in dict.fromkeys([tied[0]] + candidates):
        r, Z = containment(q, m)
        A, B, C = flag_gamma(r, Z)
        P = inversion(r, Z)
        coeff = [int(P.nth(i)) for i in range(5)]
        assert coeff == [A, 4*A+B, 6*A+2*B+C, 4*A+B, A]
        print("verified", m, "gamma", (A,B,C), "H*", coeff, "disc", B*B-4*A*C,
              "distinct negative roots", P.sqf_part().count_roots(-sp.oo, 0))
```
