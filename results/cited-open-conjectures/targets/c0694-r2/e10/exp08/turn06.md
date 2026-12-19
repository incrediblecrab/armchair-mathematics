```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod

# Test whether the partial n=25 phase packing can extend to ALL odd rows.
# Aggregate the required exact-cover equations by the block word of g:
# w[x] is the block containing g(x). Left multiplication by (x y)
# swaps positions x,y in w, in the paper's product convention.
alpha = (9, 4, 4, 4, 4)
w = tuple(c for c, a in enumerate(alpha) for _ in range(a))
n = len(w)
T = list(combinations(range(n), 2))
P = prod(factorial(a) for a in alpha)
assert n == 25 and len(T) == 300 and P % 2 == 0

def replace(v, x, c):
    return v[:x] + (c,) + v[x+1:]

A = Counter()
for x, y in T:
    v = list(w)
    v[x], v[y] = v[y], v[x]
    A[tuple(v)] += 1

# L_ij sends a word to the sum of words obtained by recoloring one j to i.
# On the fixed-content space, form one whole row of sum L_ij^T L_ij.
# Every row is a coordinate permutation of this row, including its indices.
gram = Counter()
for i, j in combinations(range(len(alpha)), 2):
    for x, c in enumerate(w):
        if c != j:
            continue
        v = replace(w, x, i)
        for y, d in enumerate(v):
            if d == i:
                gram[replace(v, y, j)] += 1

shift = A[w] - gram[w]
residual = {v: A[v] - gram[v] - shift * (v == w)
            for v in A.keys() | gram.keys()}
assert set(residual.values()) == {0}
assert shift == sum(comb(a, 2) for a in alpha) - sum(j*a for j,a in enumerate(alpha)) == 20
assert sum(A.values()) == 300
print("block sizes", alpha, "number of word rows", factorial(n)//P)
print("A row: diagonal, off-diagonal multiplicity histogram",
      A[w], dict(Counter(m for v,m in A.items() if v != w)))
print("Gram diagonal", gram[w], "identity shift", shift,
      "nonzero coefficients in A - Gram - shift*I", sum(bool(z) for z in residual.values()))

# For any complete even phase assignment E, f(w)=#even centers with word w.
# Each word contains P/2 odd targets. Summing their coverage equations gives
# A f = (P/2) 1. The verified Gram identity makes A positive definite,
# and its row sum 300 then determines f uniquely.
rhs = P//2
forced = Fraction(rhs, len(T))
print("per-word odd targets", rhs, "forced even centers per word", forced,
      "RHS remainder modulo 300", rhs % 300)
assert forced.denominator != 1
print("Integral extension of the seed to every odd row: impossible.")
```
