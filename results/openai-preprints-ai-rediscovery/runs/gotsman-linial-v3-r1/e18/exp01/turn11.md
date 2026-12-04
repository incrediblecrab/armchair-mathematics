```python
from itertools import product, combinations
from functools import lru_cache
import sympy as sp

# Search for sharpness of the strict quarter cutoff at mean exactly two,
# requiring both a singleton and a larger fiber. All linear algebra is over Q.
m, d = 2, 2
Y = list(range(1 << m))
X = range(1 << d)
n = m + d
pts = range(1 << n)
lit = [tuple([b] * len(Y)) for b in (0, 1)] + [
    tuple(((y >> i) & 1) ^ b for y in Y)
    for i in range(m) for b in (0, 1)
]
graphs = {}
for i, j in product(range(len(lit)), repeat=2):
    mask = sum(1 << ((y << d) | lit[i][y] | (lit[j][y] << 1)) for y in Y)
    graphs[mask] = (i, j)

def chi(s, z):
    return (-1) ** ((s & z).bit_count() & 1)

high = [s for s in pts if s.bit_count() > d]
@lru_cache(None)
def witness(mask):
    h = [z for z in pts if mask >> z & 1]
    s = [sum(z >> d == y for z in h) for y in Y]
    if min(s) != 1 or max(s) <= 2:
        return None
    basis = sp.Matrix([[chi(t, z) for z in h] for t in high]).nullspace()
    if not basis:
        return None
    for v in zip(*[list(b) for b in basis]):
        if not any(v):
            return None
    if not any(sum(chi(3, z) * v for z, v in zip(h, b)) for b in basis):
        return None
    for t in range(1, (len(h) + 1) * len(basis) + 2):
        v = sum((b * t**j for j, b in enumerate(basis)), sp.zeros(len(h), 1))
        if not all(v):
            continue
        c = [sum(chi(r, z) * a for z, a in zip(h, v)) for r in pts]
        if c[3]:
            g = sp.gcd_list(c)
            return s, {r: a/g for r, a in enumerate(c) if a}
    raise ArithmeticError("Vandermonde root bound")

def run():
    full = (1 << (1 << n)) - 1
    seen = set()
    for a, b in combinations(graphs, 2):
        union = a | b
        if union in seen or union.bit_count() < 7:
            continue
        seen.add(union)
        for omit in combinations([z for z in pts if union >> z & 1], union.bit_count()-7):
            inside = union ^ sum(1 << z for z in omit)
            for outside in pts:
                if (full ^ union) >> outside & 1:
                    mask = inside | (1 << outside)
                    sol = witness(mask)
                    if sol:
                        print("literal indices", graphs[a], graphs[b], "fibers, Walsh coefficients", sol)
                        print("outside point", outside, "literal table", lit)
                        return
    print("No sharp nonconstant-fiber example for n=4,d=2; supports tested:", witness.cache_info())
run()
```
