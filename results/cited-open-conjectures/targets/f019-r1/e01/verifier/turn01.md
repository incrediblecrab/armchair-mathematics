```python
from itertools import combinations
from math import comb
from fractions import Fraction
import sympy as s

X = s.symbols("a b c d e")
seed = [(0,4), (1,3), (1,4), (4,6), (0,6)]
def crosses(u, v):
    i, j = u
    k, l = v
    return i < k < j < l or k < i < l < j

assert not any(crosses(u, v) for u, v in combinations(seed, 2))
assert not crosses((2,7), (3,5))
P = {edge: s.Integer(1) for edge in combinations(range(8), 2)
     if edge[1] - edge[0] in (1, 7)}
P.update(zip(seed, X))

# Reconstruct the diagonals by coefficient-free Ptolemy exchanges.
for i, j, k, l in [(0,1,3,4), (0,4,5,6), (0,3,4,5), (0,1,2,3),
                    (1,2,3,4), (0,4,6,7), (0,2,4,7)]:
    u, v = (i,k), (j,l)
    if u not in P:
        u, v = v, u
    assert u in P and v not in P
    P[v] = s.cancel((P[i,j]*P[k,l] + P[i,l]*P[j,k]) / P[u])

def terms(expr):
    for t in s.expand(expr).as_ordered_terms():
        coeff, mon = t.as_coeff_Mul()
        exp = tuple(int(mon.as_powers_dict()[x]) for x in X)
        assert t == coeff * s.prod(x**k for x, k in zip(X, exp))
        assert coeff.is_Integer
        yield exp, int(coeff)

print("p27 =", P[2,7], "\np35 =", P[3,5])
small = list(terms(P[2,7]**2))
base = list(terms(P[3,5]))
# Columns record one factor and its five Laurent exponents. A requested
# monomial in p35^2000 has at most one vector of term multiplicities.
M = s.Matrix([(1,) + exp for exp, _ in base]).T
rows = M.T.rref()[1]
assert len(rows) == len(base)
inv = M.extract(rows, range(len(base))).inv()

def coefficient(target):
    total = 0
    for exp, coeff in small:
        rhs = s.Matrix([2000] + [t-u for t, u in zip(target, exp)])
        counts = inv * rhs.extract(rows, [0])
        if M*counts != rhs or any(not v.is_Integer or v < 0 for v in counts):
            continue
        remaining = 2000
        for count, (_, weight) in zip(counts, base):
            k = int(count)
            coeff *= comb(remaining, k) * weight**k
            remaining -= k
        assert remaining == 0
        total += coeff
    return total

row = [coefficient((-1820, 98, h, -1900, 1818)) for h in (-102,-101,-100)]
K = 202 * comb(2001,100) * comb(1901,1820)
print("coefficients / claimed K:", [str(Fraction(v, K)) for v in row])
print("strict valley:", row[1] < min(row[0], row[2]))
```
