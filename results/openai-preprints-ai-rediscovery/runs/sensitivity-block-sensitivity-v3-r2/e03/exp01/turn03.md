```python
from itertools import permutations, combinations_with_replacement
from collections import Counter

# Test an all-depth product invariant t <= a*b, with a,b the fiber sensitivities.
# Suppose the children obey it, and put c_i = a_i*b_i. A packing of k parent
# blocks uses each i at most c_i times. Thus it suffices to find nonnegative
# h_i with sum_{i in m} h_i >= 1 for every minimal accepting mask m and
# sum h_i*c_i <= A*B, where A,B are the parent fiber sensitivities.
#
# Besides stars, test supports of nonzero multilinear coefficients as witnesses.
# If S is such a support, pin all outside bits to zero. On this subcube the
# parity correlation is nonzero, so either the parity-agreement set or the
# disagreement set has more than half the vertices. All its internal edges
# are sensitive. Give direction i edge weight sqrt(c_i). The signed cube matrix
# (edge sign (-1)^(sum of bits before i)) squares to (sum_{i in S} c_i)*I
# by anticommutation and has trace zero. Hence its positive eigenspace meets
# the coordinate subspace of that majority set nontrivially. Taking entrywise
# absolute values in the Rayleigh quotient gives sensitive adjacency spectral
# radius >= sqrt(sum_{i in S} c_i).
#
# Conversely, conjugating the full weighted sensitive adjacency by the diagonal
# h(x) = prod_{x_i=1} sqrt(a_i/b_i) gives row sums <= A,B on the two fibers;
# its square has all row sums <= A*B. Thus sum_{i in S} c_i <= A*B.
# Averages of star and coefficient-support indicators are also valid h vectors.

n = 4
xs = range(1 << n)
ps = [[sum(((x >> i) & 1) << p[i] for i in range(n)) for x in xs]
      for p in permutations(range(n))]
seen, counts, residual = set(), Counter(), []
for g in range(2, 1 << (1 << n), 2):
    if g in seen:
        continue
    ones = [x for x in xs if g >> x & 1]
    seen.update(sum(1 << p[x] for x in ones) for p in ps)
    mins = [x for x in ones if not any(y != x and y & x == y for y in ones)]
    stars = {sum(1 << i for i in range(n)
                 if (g >> x ^ g >> (x ^ (1 << i))) & 1) for x in xs}
    if any(all(m & s for m in mins) for s in stars):
        counts["star"] += 1
        continue
    coef = [(g >> x) & 1 for x in xs]
    for i in range(n):
        for x in xs:
            if x >> i & 1:
                coef[x] -= coef[x ^ (1 << i)]
    monos = {x for x in xs if coef[x]}
    if any(all(m & s for m in mins) for s in monos):
        counts["coefficient"] += 1
        continue
    family = sorted(stars | monos)
    family = [s for s in family if not any(s != u and s & u == s for u in family)]
    for d in range(2, 7):
        if any(all(sum((s & m).bit_count() for s in ss) >= d for m in mins)
               for ss in combinations_with_replacement(family, d)):
            counts["average denominator " + str(d)] += 1
            break
    else:
        residual.append((hex(g), mins, family))
print("arity <= 4, normalized nonconstant representatives:", sum(counts.values()) + len(residual))
print("uniform product certificates:", dict(counts))
print("uncertified (gate, minimal masks, maximal witness supports):", residual)
```
