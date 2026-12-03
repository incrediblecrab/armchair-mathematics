```python
from itertools import combinations
from math import gcd, isqrt, prod

B = (121, 625, 2809)
e = (0, 126, 672)
assert tuple(121 + 4*t for t in e) == B  # X=121+4x, Y=8y

def order(p):
    assert p > 2 and len({t % p for t in e}) == 3
    return 1 + sum((y*y - prod(x-t for t in e)) % p == 0
                   for x in range(p) for y in range(p))

# Use two good primes that each exclude torsion at the OTHER prime.
primes = (5, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47)
orders = {p: order(p) for p in primes}
p, r = next((p,r) for p,r in combinations(primes, 2)
            if orders[r] % p and orders[p] % r and gcd(orders[p], orders[r]) == 4)
print("Torsion certificate: good reduction orders", (p, orders[p]), (r, orders[r]))
print("Cross residues:", orders[r] % p, orders[p] % r, "gcd:", gcd(orders[p], orders[r]))

# Turn 2's four global Kummer classes are all attained by infinity and the roots.
def sf(n):
    assert n
    sign = -1 if n < 0 else 1
    n = abs(n)
    for p in (2,3,7,13):
        while n % p == 0:
            n //= p
            sign = sign // p if sign % p == 0 else sign * p
    assert n == 1
    return sign

classes = [(1,1)]
for j,t in enumerate(e):
    f = [t-s if i != j else prod(t-u for u in e if u != t)
         for i,s in enumerate(e)]
    classes.append(tuple(map(sf, f[:2])))
assert set(classes) == {(1,1), (3,-14), (14,-39), (42,546)}
print("Kummer classes at infinity, then the three roots:", classes)
print("Full rational group: infinity and", [(t,0) for t in e])

S = (0,3,8,12,17,24,35,41,42,51,52,53,56)
pairs = [(i,j) for i,j in combinations(S,2) if i+j == 59]
D = sorted((j-i)**2 for i,j in pairs)
assert D == [121,625,1849,2809]
print("Reflected pairs used for the rank-zero cubic:",
      [(i,j) for i,j in pairs if (j-i)**2 in B])

def square(n):
    return n >= 0 and isqrt(n)**2 == n

finite_X = [121+4*t for t in e]
for X in finite_X:
    print("X =", X, "values for d in (0,121,625,1849,2809):",
          [X-d for d in [0]+D])
assert not any(X >= 3481 for X in finite_X)
# Stronger: even without the size restriction, the three pairs alone fail.
assert not any(all(square(X-d) for d in B) for X in finite_X)
print("Five-square survivors, even without the lower bound:",
      [X for X in finite_X if all(square(X-d) for d in [0]+D)])
benchmark = [i for i in range(57) if square(1+24*i)]
print("Q(57;24,1) =", len(benchmark), "at zero-based indices", benchmark)
```
