```python
from fractions import Fraction as F
from itertools import permutations

# Recover entries of the two missing ordinary rows from the graph itself.
# D is the outer transposition class. Adjacency means distinct and commuting.
n, k, lam, mu = 306936, 31671, 3510, 3240
r, s = 351, -81
degrees = (57477, 249458)
ell = n - 1 - k

def traces(fixed, adjacent_images):
    # tr(P_g) = 1 + x + y; tr(A P_g) = k + r*x + s*y.
    x = F(adjacent_images - k - s*(fixed - 1), r-s)
    y = fixed - 1 - x
    assert x.denominator == y.denominator == 1
    return int(x), int(y)

# An outer transposition t fixes itself and its neighbors. Every moved
# vertex x is noncommuting with x^t (they belong to the same S3).
outer = traces(k+1, 0)
print("outer transposition, eigenspace traces:", outer)

# For distinct commuting t,u, a vertex commuting with exactly one is
# sent to a noncommuting vertex by tu. A vertex x noncommuting with both
# generates Coxeter type A3 with t,u. The quotient is S4 itself:
# every nontrivial normal subgroup of S4 contains the product of the
# disjoint endpoint transpositions, whereas tu != 1. Check this case.
def mul(p, q):
    return tuple(p[i] for i in q)

def swap(a, b):
    p = list(range(4))
    p[a], p[b] = p[b], p[a]
    return tuple(p)

t, x, u = swap(0,1), swap(1,2), swap(2,3)
g = mul(t,u)
image = mul(g,mul(x,g))
assert x != image and mul(x,image) == mul(image,x)
f2 = lam + 2
adj2 = n - 2*(k+1) + f2
row2 = traces(f2, adj2)
print("product of commuting distinct vertices: fixed, adjacent images, traces:",
      f2, adj2, row2)

# Fix t. As u ranges over D, the identity, the commuting-product class,
# and the noncommuting-product class occur 1,k,ell times, by rank three.
# The D-class sum acts on each eigenspace by n*chi(t)/chi(1).
row3 = tuple((F(n*h*h, d) - d - k*c) / ell
             for d,h,c in zip(degrees, outer, row2))
assert all(a.denominator == 1 for a in row3)
row3 = tuple(map(int, row3))
f3 = 1 + sum(row3)
print("product of noncommuting vertices: fixed, adjacent images, traces:",
      f3, k+r*row3[0]+s*row3[1], row3)

# Independent check: for g=tu of order 3, if x centralizes g, tx inverts
# g. Thus tx has even order, so t and x commute by the 3-transposition
# property. Likewise u and x commute. The converse is immediate.
assert f3 == mu
for order, pair in [(2,row2),(3,row3)]:
    assert all((d-a) % order == 0 for d,a in zip(degrees,pair))
print("ordinary row filters (degree, commuting product, noncommuting product):",
      list(zip(degrees, row2, row3)))
```
