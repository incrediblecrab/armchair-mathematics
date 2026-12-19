```python
from collections import Counter
from itertools import product
from sympy import Matrix, eye, factor

axes = list(product((-1, 1), repeat=3))

def numerator(a, v):
    d = sum(x*y for x, y in zip(a, v))
    cross = (a[1]*v[2] - a[2]*v[1],
             a[2]*v[0] - a[0]*v[2],
             a[0]*v[1] - a[1]*v[0])
    return tuple(x + 2*d*y + 4*z for x, y, z in zip(v, a, cross))

def norm(v):
    return sum(x*x for x in v)

for r in (3, 5, 6):
    counts = Counter()
    failures = []
    for v in product(range(7), repeat=3):
        if norm(v) % 7 == r:
            moves = [a for a in axes if all(x % 7 == 0 for x in numerator(a, v))]
            counts[len(moves)] += 1
            if len(moves) != 2:
                failures.append((v, moves))
    print("norm mod 7:", r, "integral move count -> triples:", dict(counts),
          "first failure:", failures[:1])

bad = {v for v in product(range(5), repeat=3) if norm(v) % 5 == 2 and 0 not in v}
sign_class = {tuple(2*x % 5 for x in s): s for s in axes}
print("bad triples mod 5:", len(bad), "exactly the 2s classes:", bad == sign_class.keys())
outcomes = Counter()
for v in sorted(bad):
    s = sign_class[v]
    for a in axes:
        image = tuple(x * pow(7, -1, 5) % 5 for x in numerator(a, v))
        aligned = a == s or a == tuple(-x for x in s)
        outcome = "fixed" if image == v else "good" if 0 in image else "other bad"
        outcomes[aligned, outcome] += 1
print("(axis aligned, outcome) -> count:", dict(outcomes))

basis = list(zip(*eye(3).tolist()))
M = {a: Matrix.hstack(*(Matrix(numerator(a, e)) for e in basis)) for a in axes}
print("all eight fix axis, preserve norm, and have stated inverse:",
      all(m*Matrix(a) == 7*Matrix(a) and m.T*m == 49*eye(3)
          and M[tuple(-x for x in a)] == m.T for a, m in M.items()))
print("distinct characteristic polynomials of rotations:",
      {str(factor((m/7).charpoly().as_expr())) for m in M.values()})
print("covered n mod 7:", [n for n in range(7) if (20*n + 2) % 7 in (3, 5, 6)])
```
