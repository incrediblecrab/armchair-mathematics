```python
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pysat.solvers import Solver

# Bracket every positive row threshold of L(t) = sqrt(9/2).
D = 1 << 40
k = isqrt(9 * D * D // 2)
lo, hi = Q(k, D), Q(k + 1, D)
assert 2 * lo**2 < 9 < 2 * hi**2
cuts = []
for a in range(10):
    for b in range(10-a):
        if b and a < lo:
            cuts.append(((lo-a)/b, (hi-a)/b))
        if a and b < lo:
            cuts.append((a/(hi-b), a/(lo-b)))
cuts.sort()
samples, prev = [], Q(0)
for l, h in cuts:
    assert prev < l < h
    samples.append((prev+l)/2)
    prev = h
samples.append(prev+1)

n = 9
V = range(1 << n)
triangles = [range(i, i+3) for i in (0, 3, 6)]
pairs = [2**i + 2**j for T in triangles for i, j in combinations(T, 2)]
pins = [(-1,), *((-(2**i+1),) for i in range(n)), *((x+1,) for x in pairs)]
nbr = []
for x in V:
    ds = [[(x ^ (1 << i))+1 for i in range(n) if (x >> i) & 1 == bit]
          for bit in (0, 1)]
    nbr.append([[list(combinations(v, k)) for k in range(len(v)+1)] for v in ds])

counts = []
for t in samples:
    p, d = t.numerator, t.denominator
    def bad(c, a, b):
        return 2*(d*a+p*b)**2 >= 9*(p if c else d)**2

    # Independent short contradiction: a singleton forces every cross-triangle
    # pair through it false (three up-crossings otherwise). A true triangle
    # edge forces all triples above it true: a false triple would violate one
    # of its own row or the edge's row. A cross pair then has four up-crossings.
    assert bad(0, 3, 0) and (bad(1, 1, 2) or bad(0, 0, 1)) and bad(0, 4, 0)

    forbidden = [(c,a,b) for c in (0,1) for a in range(n+1) for b in range(n+1-a)
                 if bad(c,a,b) and not (a and bad(c,a-1,b)) and not (b and bad(c,a,b-1))]
    clauses = len(pins)
    with Solver(name='g3', bootstrap_with=pins) as s:
        for x, (up, down) in enumerate(nbr):
            for c, a, b in forbidden:
                if a >= len(up) or b >= len(down):
                    continue
                for A in up[a]:
                    for B in down[b]:
                        # f(x) != c OR at least one listed neighbor has color c.
                        s.add_clause([-(x+1), *A, *B] if c else
                                     [x+1, *(-y for y in A+B)])
                        clauses += 1
        assert s.solve() is False, t
    counts.append(clauses)

# Strict feasibility for a fixed finite table is open in t, so there
# cannot be a solution at an isolated threshold missed by these samples.
print("positive cuts:", len(cuts), "open intervals UNSAT:", len(counts),
      "clause-count range:", (min(counts), max(counts)),
      "short contradiction verified in every interval")
```
