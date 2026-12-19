```python
from itertools import combinations
from math import comb, isqrt, prod
from sympy import integer_nthroot

# An exact maximum matching certificate in the middle two layers.
L = [sum(1 << i for i in s) for s in combinations(range(5), 2)]
R = [x ^ 31 for x in L]
mate = {}
def augment(x, seen):
    for y in R:
        if x & y == x and y not in seen:
            seen.add(y)
            if y not in mate or augment(mate[y], seen):
                mate[y] = x
                return True
    return False
assert all(augment(x, set()) for x in L)
edges = [(mate[y], y) for y in sorted(mate)]
assert len({x for x,y in edges}) == len({y for x,y in edges}) == 10
assert all((x ^ y).bit_count() == 1 for x,y in edges)
print("matched masks (decimal):", edges)
print("independence cap with 0 and 31 included:", 2 + len(edges))
print("seven-word distance test:", comb(7, 2) * 6, ">", 10 * 3 * 4)

# Rational upper bound on sqrt(78); integer roots round downward only
# after the upper bound has been obtained.
H, den = 69, 1000
num = isqrt(78 * den**2) + 1
for kap in (1, 2):
    cap = int(integer_nthroot(H**den * (2*H)**(num-den) // kap**num, den)[0])
    tmax = isqrt(isqrt(cap // 1155))
    print("kappa, rigorous P cap, t cap:", kap, cap, tmax)
indices = [i for i in range(H+1) if isqrt(1+24*i)**2 == 1+24*i]
print("benchmark:", len(indices), indices)
```
