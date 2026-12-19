```python
from collections import Counter
from fractions import Fraction
from itertools import product

G, n = 4_030_387_200, 2058
H = G // n
assert G == H*n and H % 7

# Use two ATLAS maximal 7-local subgroups of He:
# M = (7:3) x L3(2), and N = 7^(1+2):(S3 x 3).
# Each normalizes a distinguished cyclic line, respectively the normal 7
# factor and the centre of O_7(N). Maximality makes it the full normalizer.
# Count elements g by their unique 7-part x and commuting 7'-part y.
def order(a, identity, mul, limit):
    v = identity
    for i in range(1, limit + 1):
        v = mul(v, a)
        if v == identity:
            return i
    raise ArithmeticError(a)

# C_He(x) in the first case is C7 x GL3(2).
def image(cols, v):
    return ((cols[0] if v & 1 else 0) ^
            (cols[1] if v & 2 else 0) ^
            (cols[2] if v & 4 else 0))

def compose(a, b):
    return tuple(image(a, v) for v in b)

gl = [a for a in product(range(1, 8), repeat=3)
      if len({image(a, v) for v in range(8)}) == 8]
assert len(gl) == 168
first = Counter(order(a, (1, 2, 4), compose, 168) for a in gl)
first = Counter({k:v for k,v in first.items() if k % 7})

# In the second case the determinant on P/Z(P) gives the action on Z(P).
# Its kernel in S3 x C3 is C3, acting on P/Z(P) by diag(2,4).
# Enumerate C_He(x) = P:C3 in Heisenberg coordinates.
def mul(a, b):
    u,v,z,i = a
    U,V,Z,j = b
    U, V = U*pow(2,i,7) % 7, V*pow(4,i,7) % 7
    return ((u+U)%7, (v+V)%7, (z+Z+u*V)%7, (i+j)%3)

second = Counter(order(a, (0,0,0,0), mul, 21)
                 for a in product(range(7),range(7),range(7),range(3)))
assert sum(second.values()) == 1029
second = Counter({k:v for k,v in second.items() if k % 7})

# A cyclic-line normalizer of order m gives G/m conjugate lines,
# with six possible generators per line. Distinct 7-parts never overlap.
counts = Counter()
for normalizer, p_regular in [(21*168, first), (343*18, second)]:
    assert G % normalizer == 0
    row = {7*k: (G//normalizer)*6*v for k,v in sorted(p_regular.items())}
    print("line normalizer", normalizer, "counts by element order", row)
    counts.update(row)
assert (21*168) % 343 != 0  # these line types are not conjugate
L = sum(counts.values())
print("two line types alone:", sorted(counts.items()))
print("certified subtotal", L, "proportion", Fraction(L,G),
      "325L-89|He|", 325*L-89*G)
```
