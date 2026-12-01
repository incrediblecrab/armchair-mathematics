```python
from collections import Counter
from itertools import combinations, product
from math import comb, prod
import sympy as sp

g = sum(1 << i for i in (11, 9, 7, 6, 5, 1, 0))
blocks = []
for m in range(1 << 12):
    w = 0
    for i in range(12):
        if m & (1 << i):
            w ^= g << i
    w |= (w.bit_count() % 2) << 23
    if w.bit_count() == 12:
        blocks.append(w >> 2)

sizes = (10, 11, 12)
counts = Counter(b.bit_count() for b in blocks)
limits = tuple(counts[h] for h in sizes)
max_meet = max((a & b).bit_count() for a, b in combinations(blocks, 2))
assert len(set(blocks)) == len(blocks) == 2576
assert limits == (616, 1344, 616) and max_meet == 8
print("Block counts, maximum intersection, integer triples:",
      limits, max_meet, prod(n + 1 for n in limits))

# Four flag-f columns: uniform baseline and the change from one block of each size.
flags = []
for mask in range(512):
    ranks = [j for j in range(8, 0, -1) if mask & (1 << (j - 1))]
    j = ranks[0] if ranks else 0
    lower = prod(comb(a, b) for a, b in zip(ranks, ranks[1:]))
    if mask & 256:
        old = comb(9, j)
        flags.append([lower * comb(22, 9) * old] +
                     [lower * (comb(h, j) - comb(h, 9) * old) for h in sizes])
    else:
        flags.append([lower * comb(22, j), 0, 0, 0])

def gamma_column(column):
    beta = list(column)
    for i in range(9):
        bit = 1 << i
        for mask in range(512):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    c = [0] * 5
    for s in range(256):  # Stable subsets of ranks 1,...,8; complement in 1,...,9.
        if not (s & (s << 1)):
            c[s.bit_count()] += beta[511 ^ s]
    return tuple(c)

columns = list(map(gamma_column, zip(*flags)))
print("Gamma coefficient vectors (ascending), baseline then per-block increments:")
for label, c in zip(("U(10,22)", *sizes), columns):
    print(label, c)

def gamma(k):
    return tuple(sum(a*b for a, b in zip((1, *k), row)) for row in zip(*columns))

# Independently check against H*=D^{-1}V from the defining incidence algebra.
# Compute the bottom row of D^{-1}; below rank 9 the lower intervals are Boolean.
def incidence_value(k, x):
    D = [(-1)**d * sum(x**i for i in range(d + 1)) for d in range(11)]
    f = [1]
    for j in range(1, 9):
        f.append(-sum(comb(j, i)*f[i]*D[j-i] for i in range(j)))
    row = [comb(22, i)*f[i] for i in range(9)]
    n9 = comb(22, 9) - sum(n*comb(h, 9) for n, h in zip(k, sizes))
    assert n9 >= 0
    row.append(-sum(n * sum(comb(h, i)*f[i]*D[9-i] for i in range(9))
                    for h, n in zip((9, *sizes), (n9, *k))))
    row.append(-sum(v*D[10-i] for i, v in enumerate(row)))
    return sum(v*(-x)**(10-i) for i, v in enumerate(row))

t = sp.symbols("t")
def poly(k):
    return sp.Poly.from_list(list(reversed(gamma(k))), t, domain=sp.ZZ)

corners = list(product(*[(0, n) for n in limits]))
polys = [poly(k) for k in corners]
for k in corners:
    c = gamma(k)
    for x in range(10):  # Ten exact evaluations determine a degree-at-most-nine polynomial.
        assert incidence_value(k, x) == sum(a*x**i*(1+x)**(9-2*i) for i, a in enumerate(c))
print("All eight corner Chow polynomials match incidence inversion.")

intervals = [p.intervals(eps=sp.Rational(1, 2**40)) for p in polys]
simple_negative = all(len(I) == 4 and all(m == 1 and b < 0 for (a, b), m in I)
                      for I in intervals)
gaps = []
if simple_negative:
    gaps = [(max(I[i][0][1] for I in intervals), min(I[i+1][0][0] for I in intervals))
            for i in range(3)]

def interior(a, b):
    for q in range(1, 257):
        v = (sp.ceiling(q*b) - 1) / sp.Integer(q)
        if a < v < b:
            return v
    return (a+b)/2

if simple_negative and all(a < b for a, b in gaps):
    points = [sp.floor(min(I[0][0][0] for I in intervals)) - 1,
              *(interior(a, b) for a, b in gaps), sp.Integer(0)]
    print("Common separators:", points)
    for i, v in enumerate(points):
        values = [(-1)**i * v.q**4 * p.eval(v) for p in polys]
        assert min(values) > 0
        print("t, min signed denominator-cleared corner value:", v, min(values))
    print("CERTIFIED: four distinct negative gamma roots throughout the box.")
else:
    axes = [[i*n//8 for i in range(9)] for n in limits]
    tested = 0
    for k in product(*axes):
        p = poly(k)
        q = p.sqf_part()
        sturm = q.sturm()
        plus = [int(sp.sign(f.LC())) for f in sturm]
        minus = [s*(-1)**f.degree() for s, f in zip(plus, sturm)]
        changes = lambda s: sum(a != b for a, b in zip(s, s[1:]))
        real = changes(minus) - changes(plus)
        tested += 1
        if real < q.degree():
            c = gamma(k)
            assert all(incidence_value(k, x) == sum(a*x**i*(1+x)**(9-2*i)
                       for i, a in enumerate(c)) for x in range(10))
            print("COUNTEREXAMPLE: k, gamma, square-free degree, real count, Sturm signs at -inf,+inf:",
                  k, c, q.degree(), real, minus, plus)
            break
    else:
        print("No common certificate obtained; no nonreal gamma root at any of", tested, "grid points.")
```
