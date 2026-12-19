```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import gcd, prod
from sympy import Matrix, eye, ones

# Realize E7 on the sum-zero hyperplane in R^8, with S8 permuting coordinates.
I, J = eye(8), ones(8)
def reflection4(S):
    u = Matrix([1 if i in S else -1 for i in range(8)])
    return 4*I - u*u.T  # four times reflection in the root u/2

# The central Weyl element -1 on the hyperplane fixes the all-ones line.
# It is the product of reflections in seven mutually orthogonal E7 roots.
Z = J/4 - I
z = eye(8)
for i in range(0, 8, 2):
    z.row_swap(i, i+1)
for S in [(0,1,2,3), (0,1,4,5), (0,1,6,7)]:
    z = z * reflection4(S)/4
assert z == Z

# Left S8-cosets are distinguished by sorting the rows of a representative.
degrees = (2,6,8,10,12,14,18)
W = prod(degrees)
base = [4*I] + [reflection4((0,)+s) for s in combinations(range(1,8), 3)]
keys = {tuple(sorted(map(tuple, B.tolist()))) for A in base for B in (A, J-A)}
assert len(keys)*40320 == W and len(keys) == 72

# The 35 half-root reflections are S8-conjugate. For one of them, group
# permutations by conjugacy under the S4 x S4 preserving its two colors.
def colored_cycles(p):
    seen, cycles = set(), []
    for i in range(8):
        if i not in seen:
            w = ()
            while i not in seen:
                seen.add(i)
                w += (int(i < 4),)
                i = p[i]
            cycles.append(min(w[k:]+w[:k] for k in range(len(w))))
    return tuple(sorted(cycles))

buckets = {}
for p in permutations(range(8)):
    buckets.setdefault(colored_cycles(p), [p, 0])[1] += 1

old, new = (11,19,43,127), (31,73,127,43)
hist = Counter()
for p, count in buckets.values():
    for A, mult in ((4*I, 1), (reflection4(range(4)), 35)):
        cp = A.extract(p, range(8)).charpoly().as_poly()
        # det(2I-w) and det(2I+w) on the seven-dimensional hyperplane.
        a, rem1 = divmod(int(cp.eval(8)), 4**8)
        b, rem2 = divmod(int(cp.eval(-8)), 3*4**8)
        assert rem1 == rem2 == 0
        for s,t in ((a,b), (b,a)):
            assert all((s % r == 0) == (t % p2 == 0) for r,p2 in zip(old,new))
            hist[s] += mult*count
assert sum(hist.values()) == W

G = 2**63 * prod(2**d-1 for d in degrees)
# C_G(x) has nonsplit E6 times a nonsplit rank-one torus, up to isogeny.
# N_G(<x>)/C_G(x) embeds in Aut(C3).
H_multiple = 2*3*2**36 * prod(2**d-(-1)**d for d in (2,5,6,8,9,12))
assert gcd(H_multiple, prod(new)) == 1

def screen(primes):
    assert all(sum(n % p == 0 for p in primes) <= 1 for n in hist)
    total = Fraction()
    for p in primes:
        assert all(n % (p*p) for n in hist)
        count = sum(c for n,c in hist.items() if n % p == 0)
        mass = Fraction(count, W)*Fraction(p-1, p)
        print("prime, Weyl count, Weyl fraction, element mass:", p, count, Fraction(count,W), mass)
        total += mass
    return total

split = screen(old)
nonsplit = screen(new)
D = G*nonsplit
assert D.denominator == 1
print("split floor, nonsplit floor, increase:", split, nonsplit, nonsplit-split)
print("nonsplit floor minus 89/325:", nonsplit-Fraction(89,325))
print("|G|, certified derangements, 325D-89|G|:", G, D, 325*D-89*G)
```
