```python
from itertools import product
from collections import Counter
import sympy as sp

x = sp.symbols("x")
orders = (1, 2, 3, 4, 6)
mods = [sp.Poly(sp.cyclotomic_poly(k, x), x, domain=sp.ZZ) for k in orders]

def evaluation_column(j):
    col = []
    for g in mods:
        r = sp.Poly(x**j, x).rem(g)
        col.extend(r.nth(i) for i in range(g.degree()))
    return col

# For F=x^8+sum(c_j*x^j), solve A*c = values - values(x^8).
A = sp.Matrix.hstack(*(sp.Matrix(evaluation_column(j)) for j in range(8)))
B = A.inv()
den = int(sp.ilcm(*(v.q for v in B)))
B = [[int(v*den) for v in B.row(i)] for i in range(8)]
offset = evaluation_column(8)

def unitsum_divisor_superset(trace):
    # z*zbar=1, z+zbar=trace, so N(a+b*z)=a*a+trace*a*b+b*b.
    return [(a,b) for a,b in product(range(-3,4), repeat=2)
            if 0 < a*a + trace*a*b + b*b <= 4]

E3, G4, E6 = map(unitsum_divisor_superset, (-1, 0, 1))
assert tuple(map(len, (E3,G4,E6))) == (18,12,18)
counts = Counter()
survivors = []
for e, z3, z4, z6 in product((1,2), E3, G4, E6):
    vals = (e,e,*z3,*z4,*z6)
    rhs = [int(a-b) for a,b in zip(vals,offset)]
    c = [sum(a*b for a,b in zip(row,rhs)) for row in B]
    counts["tuples"] += 1
    if any(v % den for v in c):
        continue
    counts["integral"] += 1
    c = tuple(v//den for v in c) + (1,)
    if c[0] != 1:
        continue
    counts["constant_1"] += 1
    if c == c[::-1]:
        continue
    counts["nonreciprocal"] += 1
    f = sp.Poly.from_list(c[::-1], x, domain=sp.ZZ)
    if not f.is_irreducible:
        continue
    counts["irreducible"] += 1
    if f.count_roots(-sp.oo,sp.oo):
        continue
    assert tuple(sum(c[j]*evaluation_column(j)[i] for j in range(9))
                 for i in range(8)) == vals
    counts["no_real_roots"] += 1
    survivors.append(c)

print("CRT denominator:",den,"stage counts:",dict(counts))
print("Survivors grouped by (F(1),F(-1)):",
      dict(Counter((sum(c),sum(a*(-1)**j for j,a in enumerate(c))) for c in survivors)))
print("Survivor coefficients in ascending order (omit the fixed endpoints 1):")
for c in sorted(survivors):
    print(c[1:-1])
```
