```python
from itertools import combinations, permutations
from math import comb, factorial
from collections import Counter
import numpy as np

# K acts on 0,...,15 as AGL(4,2) and fixes 16,...,24.
# Build five triples permuted cyclically by a linear element of K.
def times_u(x):
    return (x << 1) ^ (0b10011 if x & 8 else 0)

powers = [1]
for _ in range(14):
    powers.append(times_u(powers[-1]))
assert len(set(powers)) == 15 and times_u(powers[-1]) == 1
triples = [frozenset(powers[(3*j + 5*i) % 15] for i in range(3))
           for j in range(5)]
k = tuple(times_u(times_u(times_u(x))) if x < 16 else x for x in range(25))
assert all(frozenset(k[x] for x in triples[j]) == triples[(j+1) % 5]
           for j in range(5))
print("five unordered triples:", [sorted(b) for b in triples])
print("order-five linear map (images of 1,2,4,8):", [k[x] for x in (1,2,4,8)])

# H stabilizes {0}, the set {16,...,24}, and the unordered family of triples.
# H fixes zero, so K intersect H can be counted using only linear maps.
family = set(triples)
intersection = 0
for basis in permutations(range(1,16), 4):
    image = [0]
    for b in basis:
        image += [x ^ b for x in image]
    if len(set(image)) == 16 and all(frozenset(image[x] for x in s) in family
                                     for s in triples):
        intersection += 1
H = factorial(9) * factorial(3)**5 * factorial(5)
print("|H|, |K intersect H|:", H, intersection)

# Certify invertibility of the transposition sum on arrangements with stabilizer H.
# Lift functions to labeled triples, symmetric in their five labels. For each
# pair of blocks, freeze all other blocks and test the cross-swap operator A.
def cross_swap_bound(a, b, unordered):
    r, n = min(a,b), a+b
    full = (1 << n) - 1
    def key(x):
        return min(x, full ^ x) if unordered else x
    def masks(s):
        return [sum(1 << i for i in t) for t in combinations(range(n), s)]
    states = sorted({key(x) for x in masks(r)})
    index = {x:i for i,x in enumerate(states)}
    A = np.zeros((len(states), len(states)), dtype=np.int64)
    for i, x in enumerate(states):
        for p in range(n):
            if x & (1 << p):
                for q in range(n):
                    if not x & (1 << q):
                        A[i, index[key(x ^ (1 << p) ^ (1 << q))]] += 1
    assert np.array_equal(A, A.T) and np.all(A.sum(axis=1) == a*b)
    I = np.eye(len(states), dtype=np.int64)
    if unordered:
        assert a == b == 3 and np.array_equal(A + I, np.ones_like(A))
        return len(states), 1
    lower = masks(r-1)
    B = np.array([[int((x & y) == y) for y in lower] for x in states],
                 dtype=np.int64)
    assert np.array_equal(A + r*I, B @ B.T)
    return len(states), r

sizes = [9,3,3,3,3,3,1]
within = sum(comb(s,2) for s in sizes)
types = Counter((a,b,a == b == 3) for a,b in combinations(sizes,2))
penalty = 0
for (a,b,unordered), count in types.items():
    dim, shift = cross_swap_bound(a,b,unordered)
    penalty += count*shift
    print("block pair, multiplicity, fiber dimension, certified lower bound:",
          (a,b), count, dim, -shift)
print("within-block diagonal, total lower bound:", within, within-penalty)
assert within - penalty > 0
assert within + sum(m*a*b for (a,b,_),m in types.items()) == comb(25,2)

# A tiling even half gives A f = (|H|/2) 1 for the counts f on H-cosets.
# Invertibility forces f(H) = |H|/600; K-invariance requires |K intersect H| to divide it.
forced, remainder = divmod(H, 2*comb(25,2))
assert remainder == 0
print("forced |E intersect H|, residue mod 5, residue mod |K intersect H|:",
      forced, forced % 5, forced % intersection)
```
